/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Stated
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Surface.PlaneMaps

/-!
# A squeeze of the half-disc towards the boundary, with compact support

A wall curve of a surface does not meet the boundary, so in a chart at the boundary it stays at
a positive distance from the boundary side of the standard half-disc.  To bring the half-disc of
such a chart off the wall by an ambient move, this file builds a smooth family of
diffeomorphisms of the plane which squeeze the rectangle `0 ≤ z₀ ≤ 27/10`, `|z₁| ≤ 27/10` into
the strip `z₀ < 2 a`, move only the points of the rectangle `a ≤ z₀ ≤ 29/10`, `|z₁| ≤ 29/10`,
and keep the second coordinate of every point.

## Main definitions

* `Skein.squeezeFn a`: an increasing smooth function which is the identity on `(-∞, a]` and on
  `[29/10, ∞)` and takes `[0, 27/10]` into `[0, 2 a)`.
* `Skein.squeezeFlow a`: the smooth family of maps
  `(v, (z₀, z₁)) ↦ (z₀ + θ(v) χ(z₁) (squeezeFn a z₀ - z₀), z₁)` of the plane, from the identity at
  the time `0` to the squeeze at the time `1`.
* `Skein.halfDiscSqueeze a`: the squeeze at the time `1`, read on the closed half-plane.

## Main statements

* `Skein.injective_squeezeFlow`, `Skein.isLocalDiffeomorphAt_squeezeFlow`: at every time the
  squeeze of the plane is an injective local diffeomorphism.
* `Skein.squeezeFlow_of_notMem`, `Skein.squeezeFlow_mem`: it moves only the points of a compact
  rectangle and maps the open rectangle `0 < z₀ < 3`, `|z₁| < 3` into itself.
* `Skein.contMDiff_halfDiscSqueeze`, `Skein.preserves_halfDiscSqueeze`,
  `Skein.injective_halfDiscSqueeze`: the squeeze of the half-plane is smooth, preserves the
  standard orientation and is injective.
-/

open Set Filter Topology Function
open scoped ContDiff Manifold

noncomputable section

namespace Skein

/-! ### The squeeze of the line -/

/-- The squashing function stays below the identity. -/
theorem unitSquash_le_self (v : ℝ) : unitSquash v ≤ v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [unitSquash_of_nonpos hv]
  · unfold unitSquash
    exact div_le_self hv.le (by nlinarith [expNegInvGlue.nonneg v])

/-- The squeeze of the line at the scale `a`: a smooth increasing function which is the identity
on `(-∞, a]` and stays below `2 a`. -/
def squeezeLine (a x : ℝ) : ℝ :=
  a + a * unitSquash ((x - a) / a)

/-- The squeeze of the line is smooth. -/
theorem contDiff_squeezeLine (a : ℝ) : ContDiff ℝ ∞ (squeezeLine a) :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_unitSquash.comp ((contDiff_id.sub contDiff_const).div_const a)))

/-- The squeeze of the line at the scale `a` is the identity on `(-∞, a]`. -/
theorem squeezeLine_of_le {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ a) : squeezeLine a x = x := by
  have h : (x - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  rw [squeezeLine, unitSquash_of_nonpos h]
  field_simp
  ring

/-- The squeeze of the line at the scale `a` stays below `2 a`. -/
theorem squeezeLine_lt {a : ℝ} (ha : 0 < a) (x : ℝ) : squeezeLine a x < 2 * a := by
  have h := unitSquash_lt_one ((x - a) / a)
  unfold squeezeLine
  nlinarith

/-- The squeeze of the line stays below the identity. -/
theorem squeezeLine_le_self {a : ℝ} (ha : 0 < a) (x : ℝ) : squeezeLine a x ≤ x := by
  have h := unitSquash_le_self ((x - a) / a)
  have h2 : a * ((x - a) / a) = x - a := by
    field_simp
  unfold squeezeLine
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

/-- The derivative of the squeeze of the line. -/
theorem hasDerivAt_squeezeLine {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (squeezeLine a) (deriv unitSquash ((x - a) / a)) x := by
  have h1 : HasDerivAt unitSquash (deriv unitSquash ((x - a) / a)) ((x - a) / a) :=
    (contDiff_unitSquash.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x - a) / a) (1 / a) x :=
    ((hasDerivAt_id x).sub_const a).div_const a
  have h3 := ((h1.comp x h2).const_mul a).const_add a
  refine h3.congr_deriv ?_
  field_simp

/-- The squeeze of the line has positive derivative. -/
theorem deriv_squeezeLine_pos {a : ℝ} (ha : a ≠ 0) (x : ℝ) : 0 < deriv (squeezeLine a) x := by
  rw [(hasDerivAt_squeezeLine ha x).deriv]
  exact deriv_unitSquash_pos _

/-- The cut-off of the squeeze: `1` on `(-∞, 27/10]` and `0` on `[29/10, ∞)`. -/
def squeezeCut (x : ℝ) : ℝ :=
  Real.smoothTransition (29 / 2 - 5 * x)

/-- The cut-off of the squeeze is smooth. -/
theorem contDiff_squeezeCut : ContDiff ℝ ∞ squeezeCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The cut-off of the squeeze is `1` on `(-∞, 27/10]`. -/
theorem squeezeCut_of_le {x : ℝ} (hx : x ≤ 27 / 10) : squeezeCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off of the squeeze is `0` on `[29/10, ∞)`. -/
theorem squeezeCut_of_ge {x : ℝ} (hx : 29 / 10 ≤ x) : squeezeCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off of the squeeze is nonnegative. -/
theorem squeezeCut_nonneg (x : ℝ) : 0 ≤ squeezeCut x :=
  Real.smoothTransition.nonneg _

/-- The cut-off of the squeeze is at most `1`. -/
theorem squeezeCut_le_one (x : ℝ) : squeezeCut x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off of the squeeze is decreasing. -/
theorem deriv_squeezeCut_nonpos (x : ℝ) : deriv squeezeCut x ≤ 0 := by
  have h : Antitone squeezeCut := fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  exact h.deriv_nonpos

/-- The squeeze of the half-line `[0, ∞)` at the scale `a` with compact support: the squeeze of
the line on `[0, 27/10]` and the identity on `[29/10, ∞)`. -/
def squeezeFn (a x : ℝ) : ℝ :=
  x + squeezeCut x * (squeezeLine a x - x)

/-- The squeeze with compact support is smooth. -/
theorem contDiff_squeezeFn (a : ℝ) : ContDiff ℝ ∞ (squeezeFn a) :=
  contDiff_id.add (contDiff_squeezeCut.mul ((contDiff_squeezeLine a).sub contDiff_id))

/-- The squeeze with compact support at the scale `a` is the identity on `(-∞, a]`. -/
theorem squeezeFn_of_le {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ a) : squeezeFn a x = x := by
  rw [squeezeFn, squeezeLine_of_le ha hx, sub_self, mul_zero, add_zero]

/-- On `(-∞, 27/10]` the squeeze with compact support is the squeeze of the line. -/
theorem squeezeFn_of_le_cut (a : ℝ) {x : ℝ} (hx : x ≤ 27 / 10) :
    squeezeFn a x = squeezeLine a x := by
  rw [squeezeFn, squeezeCut_of_le hx]
  ring

/-- The squeeze with compact support is the identity on `[29/10, ∞)`. -/
theorem squeezeFn_of_ge (a : ℝ) {x : ℝ} (hx : 29 / 10 ≤ x) : squeezeFn a x = x := by
  rw [squeezeFn, squeezeCut_of_ge hx, zero_mul, add_zero]

/-- The squeeze with compact support stays below the identity. -/
theorem squeezeFn_le_self {a : ℝ} (ha : 0 < a) (x : ℝ) : squeezeFn a x ≤ x := by
  have h1 := squeezeCut_nonneg x
  have h2 := squeezeLine_le_self ha x
  unfold squeezeFn
  nlinarith

/-- The derivative of the squeeze with compact support. -/
theorem hasDerivAt_squeezeFn (a x : ℝ) :
    HasDerivAt (squeezeFn a)
      (1 + (deriv squeezeCut x * (squeezeLine a x - x) +
        squeezeCut x * (deriv (squeezeLine a) x - 1))) x := by
  have h1 : HasDerivAt squeezeCut (deriv squeezeCut x) x :=
    (contDiff_squeezeCut.differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (squeezeLine a) (deriv (squeezeLine a) x) x :=
    ((contDiff_squeezeLine a).differentiable (by simp) x).hasDerivAt
  exact (hasDerivAt_id x).add (h1.mul (h2.sub (hasDerivAt_id x)))

/-- The squeeze with compact support has positive derivative. -/
theorem deriv_squeezeFn_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < deriv (squeezeFn a) x := by
  rw [(hasDerivAt_squeezeFn a x).deriv]
  have h1 := deriv_squeezeCut_nonpos x
  have h2 := squeezeLine_le_self ha x
  have h3 := squeezeCut_nonneg x
  have h4 := squeezeCut_le_one x
  have h5 := deriv_squeezeLine_pos ha.ne' x
  nlinarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg h3 h5.le]

/-- The squeeze with compact support is strictly increasing. -/
theorem strictMono_squeezeFn {a : ℝ} (ha : 0 < a) : StrictMono (squeezeFn a) :=
  strictMono_of_deriv_pos (deriv_squeezeFn_pos ha)

/-- The squeeze with compact support fixes `0`. -/
theorem squeezeFn_zero {a : ℝ} (ha : 0 < a) : squeezeFn a 0 = 0 :=
  squeezeFn_of_le ha ha.le

/-- On `[0, 27/10]` the squeeze takes its values in `[0, 2 a)`. -/
theorem squeezeFn_lt {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ 27 / 10) : squeezeFn a x < 2 * a := by
  rw [squeezeFn_of_le_cut a hx]
  exact squeezeLine_lt ha x

/-- The cut-off across the half-disc: `1` where `|y| ≤ 27/10` and `0` where `|y| ≥ 29/10`. -/
def squeezeCutAcross (y : ℝ) : ℝ :=
  Real.smoothTransition (841 / 100 - y ^ 2)

/-- The cut-off across the half-disc is smooth. -/
theorem contDiff_squeezeCutAcross : ContDiff ℝ ∞ squeezeCutAcross :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- The cut-off across the half-disc is `1` where `|y| ≤ 27/10`. -/
theorem squeezeCutAcross_of_abs_le {y : ℝ} (hy : |y| ≤ 27 / 10) : squeezeCutAcross y = 1 := by
  have h := abs_le.1 hy
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The cut-off across the half-disc is `0` where `|y| ≥ 29/10`. -/
theorem squeezeCutAcross_of_le_abs {y : ℝ} (hy : 29 / 10 ≤ |y|) : squeezeCutAcross y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : (29 / 10 : ℝ) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
  rw [sq_abs] at h
  linarith

/-- The cut-off across the half-disc is nonnegative. -/
theorem squeezeCutAcross_nonneg (y : ℝ) : 0 ≤ squeezeCutAcross y :=
  Real.smoothTransition.nonneg _

/-- The cut-off across the half-disc is at most `1`. -/
theorem squeezeCutAcross_le_one (y : ℝ) : squeezeCutAcross y ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### The squeeze of the plane towards the line `z₀ = 0` -/

/-- The coordinates of the plane are smooth. -/
theorem contDiff_euclideanCoord (k : Fin 2) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z k :=
  ContinuousLinearMap.contDiff
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The squeeze of the plane towards the line `z₀ = 0`, at the scale `a` and the time `v`: the
point `(z₀, z₁)` goes to `(z₀ + θ(v) χ(z₁) (ρ(z₀) - z₀), z₁)`, where `ρ` is the squeeze of the
half-line with compact support, `χ` is the cut-off across and `θ` is the smooth step.  It moves
only the points of the rectangle `a ≤ z₀ ≤ 29/10`, `|z₁| ≤ 29/10`. -/
def squeezeFlow (a : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p.2 + (Real.smoothTransition p.1 * squeezeCutAcross (p.2 1) *
    (squeezeFn a (p.2 0) - p.2 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The first coordinate of a squeezed point of the plane. -/
theorem squeezeFlow_apply_zero (a v : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    squeezeFlow a (v, z) 0 =
      z 0 + Real.smoothTransition v * squeezeCutAcross (z 1) * (squeezeFn a (z 0) - z 0) := by
  simp [squeezeFlow]

/-- The squeeze of the plane does not change the second coordinate. -/
theorem squeezeFlow_apply_one (a v : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    squeezeFlow a (v, z) 1 = z 1 := by
  simp [squeezeFlow]

/-- The squeeze of the plane is smooth in the time and the point together. -/
theorem contDiff_squeezeFlow (a : ℝ) : ContDiff ℝ ∞ (squeezeFlow a) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (contDiff_euclideanCoord 0).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (contDiff_euclideanCoord 1).comp contDiff_snd
  unfold squeezeFlow
  exact contDiff_snd.add
    ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_squeezeCutAcross.comp h1)).mul
        (((contDiff_squeezeFn a).comp h0).sub h0)).smul contDiff_const)

/-- The squeeze of the plane at a given time is smooth. -/
theorem contDiff_squeezeFlow_apply (a v : ℝ) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => squeezeFlow a (v, z) :=
  (contDiff_squeezeFlow a).comp (contDiff_const.prodMk contDiff_id)

/-- The squeeze of the plane at the time `0` is the identity. -/
theorem squeezeFlow_zero (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : squeezeFlow a (0, z) = z := by
  simp [squeezeFlow, Real.smoothTransition.zero]

/-- The squeeze of the plane moves only the points of the rectangle `a ≤ z₀ ≤ 29/10`,
`|z₁| ≤ 29/10`. -/
theorem squeezeFlow_of_notMem {a : ℝ} (ha : 0 < a) (v : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ 29 / 10 ∧ |z 1| ≤ 29 / 10}) :
    squeezeFlow a (v, z) = z := by
  have key : Real.smoothTransition v * squeezeCutAcross (z 1) * (squeezeFn a (z 0) - z 0) = 0 := by
    by_cases h1 : a ≤ z 0
    · by_cases h2 : z 0 ≤ 29 / 10
      · have h3 : 29 / 10 ≤ |z 1| := by
          by_contra h3
          exact hz ⟨h1, h2, (not_le.1 h3).le⟩
        rw [squeezeCutAcross_of_le_abs h3, mul_zero, zero_mul]
      · rw [squeezeFn_of_ge a (not_le.1 h2).le, sub_self, mul_zero]
    · rw [squeezeFn_of_le ha (not_le.1 h1).le, sub_self, mul_zero]
  rw [squeezeFlow, key, zero_smul, add_zero]

/-- The first coordinate of the squeezed point lies between the squeeze of the first coordinate
and the first coordinate. -/
theorem squeezeFn_le_squeezeFlow_apply_zero {a : ℝ} (ha : 0 < a) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    squeezeFn a (z 0) ≤ squeezeFlow a (v, z) 0 ∧ squeezeFlow a (v, z) 0 ≤ z 0 := by
  have h1 := Real.smoothTransition.nonneg v
  have h2 := Real.smoothTransition.le_one v
  have h3 := squeezeCutAcross_nonneg (z 1)
  have h4 := squeezeCutAcross_le_one (z 1)
  have h5 := squeezeFn_le_self ha (z 0)
  have h6 : 0 ≤ Real.smoothTransition v * squeezeCutAcross (z 1) := mul_nonneg h1 h3
  have h7 : Real.smoothTransition v * squeezeCutAcross (z 1) ≤ 1 := mul_le_one₀ h2 h3 h4
  rw [squeezeFlow_apply_zero]
  constructor
  · nlinarith
  · nlinarith

/-- The squeeze of the plane maps the open rectangle `0 < z₀ < 3`, `|z₁| < 3` into itself. -/
theorem squeezeFlow_mem {a : ℝ} (ha : 0 < a) (v : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ z 0 < 3 ∧ |z 1| < 3}) :
    squeezeFlow a (v, z) ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ z 0 < 3 ∧ |z 1| < 3} := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨h4, h5⟩ := squeezeFn_le_squeezeFlow_apply_zero ha v z
  have h6 : 0 < squeezeFn a (z 0) := by
    have := strictMono_squeezeFn ha h1
    rwa [squeezeFn_zero ha] at this
  refine ⟨lt_of_lt_of_le h6 h4, lt_of_le_of_lt h5 h2, ?_⟩
  rw [squeezeFlow_apply_one]
  exact h3

/-- The squeeze of the plane at any time is injective. -/
theorem injective_squeezeFlow {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Injective fun z => squeezeFlow a (v, z) := by
  intro z z' h
  have e1 : z 1 = z' 1 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simpa only [squeezeFlow_apply_one] using this
  have e0 : squeezeFlow a (v, z) 0 = squeezeFlow a (v, z') 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  rw [squeezeFlow_apply_zero, squeezeFlow_apply_zero, ← e1] at e0
  set l := Real.smoothTransition v * squeezeCutAcross (z 1) with hl
  have h6 : 0 ≤ l := mul_nonneg (Real.smoothTransition.nonneg v) (squeezeCutAcross_nonneg _)
  have h7 : l ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one v) (squeezeCutAcross_nonneg _)
    (squeezeCutAcross_le_one _)
  have key : ∀ x y : ℝ, x < y →
      x + l * (squeezeFn a x - x) < y + l * (squeezeFn a y - y) := by
    intro x y hxy
    have h8 := strictMono_squeezeFn ha hxy
    rcases le_or_gt l (1 / 2) with h9 | h9
    · nlinarith
    · nlinarith
  have e0' : z 0 = z' 0 := by
    rcases lt_trichotomy (z 0) (z' 0) with h8 | h8 | h8
    · exact absurd e0 (key _ _ h8).ne
    · exact h8
    · exact absurd e0 (key _ _ h8).ne'
  ext k
  fin_cases k
  · exact e0'
  · exact e1

/-- The derivative of the squeeze of the plane at any time is the identity plus a map with values
on the first axis, whose value `φ e₀` on the first vector `e₀` of the standard basis satisfies
`0 < 1 + φ e₀`. -/
theorem exists_hasFDerivAt_squeezeFlow {a : ℝ} (ha : 0 < a) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, 0 < 1 + φ (EuclideanSpace.single 0 1) ∧
      HasFDerivAt (fun z => squeezeFlow a (v, z))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          φ.smulRight (EuclideanSpace.single 0 1)) z := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set c := Real.smoothTransition v with hc
  -- the displacement
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    c * squeezeCutAcross (z 1) * (squeezeFn a (z 0) - z 0) with hg
  have hgs : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (contDiff_squeezeCutAcross.comp (contDiff_euclideanCoord 1))).mul
      (((contDiff_squeezeFn a).comp (contDiff_euclideanCoord 0)).sub (contDiff_euclideanCoord 0))
  have hF : (fun z => squeezeFlow a (v, z)) = fun z => z + g z • e₀ := rfl
  have hgd : HasFDerivAt g (fderiv ℝ g z) z := (hgs.differentiable (by simp) z).hasFDerivAt
  -- the derivative of the displacement along the first coordinate
  have hdir : fderiv ℝ g z e₀ = c * squeezeCutAcross (z 1) * (deriv (squeezeFn a) (z 0) - 1) := by
    have hl : HasDerivAt (fun t : ℝ => z + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
    have hgd' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • e₀) := by
      simpa using hgd
    have h1 : HasDerivAt (fun t : ℝ => g (z + t • e₀)) (fderiv ℝ g z e₀) 0 := by
      have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hgd' hl
      exact h
    have h2 : HasDerivAt (fun t : ℝ => c * squeezeCutAcross (z 1) *
        (squeezeFn a (z 0 + t) - (z 0 + t)))
        (c * squeezeCutAcross (z 1) * (deriv (squeezeFn a) (z 0) - 1)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      have h4 : HasDerivAt (squeezeFn a) (deriv (squeezeFn a) (z 0)) (z 0 + 0) := by
        rw [add_zero]
        exact ((contDiff_squeezeFn a).differentiable (by simp) _).hasDerivAt
      have h5 := (h4.comp 0 h3).sub h3
      have h6 := h5.const_mul (c * squeezeCutAcross (z 1))
      simpa using h6
    have e : (fun t : ℝ => g (z + t • e₀)) = fun t : ℝ => c * squeezeCutAcross (z 1) *
        (squeezeFn a (z 0 + t) - (z 0 + t)) := by
      funext t
      simp [hg, he₀]
    rw [e] at h1
    exact h1.unique h2
  refine ⟨fderiv ℝ g z, ?_, ?_⟩
  · rw [hdir]
    have h1 := Real.smoothTransition.nonneg v
    have h2 := Real.smoothTransition.le_one v
    have h3 := squeezeCutAcross_nonneg (z 1)
    have h4 := squeezeCutAcross_le_one (z 1)
    have h5 := deriv_squeezeFn_pos ha (z 0)
    have h6 : 0 ≤ c * squeezeCutAcross (z 1) := mul_nonneg h1 h3
    have h7 : c * squeezeCutAcross (z 1) ≤ 1 := mul_le_one₀ h2 h3 h4
    rcases le_or_gt (c * squeezeCutAcross (z 1)) (1 / 2) with h8 | h8
    · nlinarith
    · nlinarith
  · rw [hF]
    exact (hasFDerivAt_id z).add (hgd.smul_const e₀)

/-- The squeeze of the plane at any time is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_squeezeFlow {a : ℝ} (ha : 0 < a) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z => squeezeFlow a (v, z)) z := by
  obtain ⟨φ, hpos, hFd⟩ := exists_hasFDerivAt_squeezeFlow ha v z
  have hinj : Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      φ.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw' : w + φ w • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by simpa using hw
    have h1 : φ w * (1 + φ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 := by
      have := congrArg φ hw'
      rw [map_add, map_smul, map_zero, smul_eq_mul] at this
      linear_combination this
    have h2 : φ w = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hpos.ne'
    rwa [h2, zero_smul, add_zero] at hw'
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (contDiff_squeezeFlow_apply a v).contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hFd.fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin 2)) + φ.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hinj⟩

/-- At the time `1`, the squeeze of the plane is the squeeze of the first coordinate on the
rectangle `z₀ ≤ 27/10`, `|z₁| ≤ 27/10`. -/
theorem squeezeFlow_one_apply_zero (a : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (h1 : |z 1| ≤ 27 / 10) : squeezeFlow a (1, z) 0 = squeezeFn a (z 0) := by
  rw [squeezeFlow_apply_zero, Real.smoothTransition.one, squeezeCutAcross_of_abs_le h1]
  ring

/-! ### The squeeze of the half-plane towards its boundary -/

/-- The squeeze of the plane maps the closed half-plane `z₀ ≥ 0` into itself. -/
theorem squeezeFlow_mem_range {a : ℝ} (ha : 0 < a) (v : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ range (𝓡∂ 2)) : squeezeFlow a (v, y) ∈ range (𝓡∂ 2) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hy ⊢
  have h0 : 0 ≤ squeezeFn a (y 0) := by
    have h := (strictMono_squeezeFn ha).monotone (show (0 : ℝ) ≤ y 0 from hy)
    rwa [squeezeFn_zero ha] at h
  exact h0.trans (squeezeFn_le_squeezeFlow_apply_zero ha v y).1

/-- The squeeze of the closed half-plane towards its boundary, at the scale `a`: the squeeze of
the plane at the time `1`, read on the half-plane. -/
def halfDiscSqueeze (a : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (squeezeFlow a (1, x.1))

/-- The coordinates of the squeezed point of the half-plane. -/
theorem halfDiscSqueeze_val {a : ℝ} (ha : 0 < a) (x : EuclideanHalfSpace 2) :
    (halfDiscSqueeze a x).val = squeezeFlow a (1, x.val) :=
  (𝓡∂ 2).right_inv (squeezeFlow_mem_range ha 1 ⟨x, rfl⟩)

/-- Read through the model, the squeeze of the half-plane is the squeeze of the plane at the
time `1`. -/
theorem model_halfDiscSqueeze {a : ℝ} (ha : 0 < a) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfDiscSqueeze a ((𝓡∂ 2).symm y)) = squeezeFlow a (1, y) := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  exact halfDiscSqueeze_val ha x

/-- The squeeze of the half-plane is continuous. -/
theorem continuous_halfDiscSqueeze (a : ℝ) : Continuous (halfDiscSqueeze a) :=
  (𝓡∂ 2).continuous_symm.comp
    ((contDiff_squeezeFlow_apply a 1).continuous.comp continuous_subtype_val)

/-- The squeeze of the half-plane is smooth. -/
theorem contMDiff_halfDiscSqueeze {a : ℝ} (ha : 0 < a) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfDiscSqueeze a) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact (contDiff_squeezeFlow_apply a 1).contDiffOn.congr fun y hy => model_halfDiscSqueeze ha hy

/-- The squeeze of the half-plane preserves the standard orientation. -/
theorem preserves_halfDiscSqueeze {a : ℝ} (ha : 0 < a) :
    halfPlaneOrientation.Preserves halfPlaneOrientation (halfDiscSqueeze a) := by
  refine (Manifold.Orientation.preserves_ofModel_iff _ (continuous_halfDiscSqueeze a)
    ((contDiff_squeezeFlow_apply a 1).differentiable (by simp))
    fun y hy => model_halfDiscSqueeze ha hy).2 fun x => ?_
  obtain ⟨φ, hpos, hFd⟩ := exists_hasFDerivAt_squeezeFlow ha 1 ((𝓡∂ 2) x)
  rw [hFd.fderiv, HalfPlaneBoundary.det_eq]
  simpa using hpos

/-- The squeeze of the half-plane is injective. -/
theorem injective_halfDiscSqueeze {a : ℝ} (ha : 0 < a) : Injective (halfDiscSqueeze a) := by
  intro x y h
  refine Subtype.ext (injective_squeezeFlow ha 1 ?_)
  show squeezeFlow a (1, x.val) = squeezeFlow a (1, y.val)
  rw [← halfDiscSqueeze_val ha x, ← halfDiscSqueeze_val ha y, h]

/-- The squeeze of the half-plane does not change the second coordinate. -/
theorem halfDiscSqueeze_val_one {a : ℝ} (ha : 0 < a) (x : EuclideanHalfSpace 2) :
    (halfDiscSqueeze a x).val 1 = x.val 1 := by
  rw [halfDiscSqueeze_val ha, squeezeFlow_apply_one]

/-- The squeeze of the half-plane does not increase the first coordinate. -/
theorem halfDiscSqueeze_val_zero_le {a : ℝ} (ha : 0 < a) (x : EuclideanHalfSpace 2) :
    (halfDiscSqueeze a x).val 0 ≤ x.val 0 := by
  rw [halfDiscSqueeze_val ha]
  exact (squeezeFn_le_squeezeFlow_apply_zero ha 1 x.val).2

/-- On the points with `|x₁| ≤ 27/10`, the squeeze of the half-plane is the squeeze of the first
coordinate. -/
theorem halfDiscSqueeze_val_zero {a : ℝ} (ha : 0 < a) {x : EuclideanHalfSpace 2}
    (hx : |x.val 1| ≤ 27 / 10) : (halfDiscSqueeze a x).val 0 = squeezeFn a (x.val 0) := by
  rw [halfDiscSqueeze_val ha, squeezeFlow_one_apply_zero a hx]

/-- The squeeze of the half-plane does not move the points outside the rectangle
`a ≤ x₀ ≤ 29/10`, `|x₁| ≤ 29/10`. -/
theorem halfDiscSqueeze_of_notMem {a : ℝ} (ha : 0 < a) {x : EuclideanHalfSpace 2}
    (hx : x.val ∉ {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ 29 / 10 ∧ |z 1| ≤ 29 / 10}) :
    halfDiscSqueeze a x = x := by
  rw [halfDiscSqueeze, squeezeFlow_of_notMem ha 1 hx]
  exact (𝓡∂ 2).left_inv x

/-- The squeeze of the half-plane sends exactly the boundary points to boundary points. -/
theorem halfDiscSqueeze_val_zero_eq_zero_iff {a : ℝ} (ha : 0 < a) (x : EuclideanHalfSpace 2) :
    (halfDiscSqueeze a x).val 0 = 0 ↔ x.val 0 = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos : 0 < x.val 0 := lt_of_le_of_ne x.2 (Ne.symm hx)
    have h1 := strictMono_squeezeFn ha hpos
    rw [squeezeFn_zero ha] at h1
    have h2 := (squeezeFn_le_squeezeFlow_apply_zero ha 1 x.val).1
    rw [← halfDiscSqueeze_val ha, h] at h2
    exact absurd h1 (not_lt.2 h2)
  · intro h
    rw [halfDiscSqueeze_of_notMem ha fun hmem => ?_, h]
    have h1 : a ≤ x.val 0 := hmem.1
    rw [h] at h1
    exact absurd ha (not_lt.2 h1)

end Skein
