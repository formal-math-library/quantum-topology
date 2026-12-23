/-
Extension of a change of parameter of one side of the ideal triangle to the triangle.
-/
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Side extension

An increasing diffeomorphism `c` of the open side `0` of the ideal triangle, read in the
parameter of the side, extends to a homeomorphism of the ideal triangle which is smooth with
positive Jacobian, up to the sides, and is the identity near the two other sides.

In the plane coordinates `(s, t)` of the triangle the side `0` is the segment `t = 0`, and the
parabolas `t = a s (1 - s)` run from its vertex `0` to its vertex `1`.  The extension keeps
each parabola and moves its points by the increasing bijection
`s ↦ (1 - χ a) c s + χ a s` of the open interval, where the cut-off `χ` vanishes near `0` and
is `1` from `1 / 3` on; so it is `c` on the side and the identity above the parabola of
`a = 1 / 3`, a set which contains the two other sides.

## Main statements

* `Surface.exists_homeomorph_idealTriangle_of_side`: the side extension.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace SideExtension

/-! ### The cut-off and the family of bijections of the interval -/

/-- The cut-off: a smooth function with values in `[0, 1]` which vanishes up to `1 / 6` and
is `1` from `1 / 3` on. -/
def cutoff (a : ℝ) : ℝ := Real.smoothTransition (6 * a - 1)

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (a : ℝ) : 0 ≤ cutoff a := Real.smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem cutoff_le_one (a : ℝ) : cutoff a ≤ 1 := Real.smoothTransition.le_one _

/-- The cut-off vanishes up to `1 / 6`. -/
theorem cutoff_of_le {a : ℝ} (h : a ≤ 1 / 6) : cutoff a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is `1` from `1 / 3` on. -/
theorem cutoff_of_ge {a : ℝ} (h : 1 / 3 ≤ a) : cutoff a = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The family of maps of the interval: at the parameter `a` the barycentre of `c` and of the
identity with the weights `1 - cutoff a` and `cutoff a`. -/
def blend (c : ℝ → ℝ) (a s : ℝ) : ℝ := (1 - cutoff a) * c s + cutoff a * s

/-- From the parameter `1 / 3` on, the map of the family is the identity. -/
theorem blend_of_ge (c : ℝ → ℝ) {a : ℝ} (h : 1 / 3 ≤ a) (s : ℝ) : blend c a s = s := by
  rw [blend, cutoff_of_ge h]
  ring

/-- Up to the parameter `1 / 6`, the map of the family is the given map. -/
theorem blend_of_le (c : ℝ → ℝ) {a : ℝ} (h : a ≤ 1 / 6) (s : ℝ) : blend c a s = c s := by
  rw [blend, cutoff_of_le h]
  ring

variable {c : ℝ → ℝ}

/-- The maps of the family map the open interval into itself. -/
theorem blend_mem (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1)) (a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    blend c a s ∈ Ioo (0 : ℝ) 1 := by
  have h0 := cutoff_nonneg a
  have h1 := cutoff_le_one a
  obtain ⟨hc0, hc1⟩ := hmaps hs
  obtain ⟨hs0, hs1⟩ := hs
  unfold blend
  constructor
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · have := mul_pos h hs0
      have := mul_nonneg (sub_nonneg.2 h1) hc0.le
      linarith
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · have : cutoff a * s < cutoff a * 1 := mul_lt_mul_of_pos_left hs1 h
      have : (1 - cutoff a) * c s ≤ (1 - cutoff a) * 1 :=
        mul_le_mul_of_nonneg_left hc1.le (sub_nonneg.2 h1)
      linarith

/-- The maps of the family are increasing on the open interval. -/
theorem strictMonoOn_blend (hmono : StrictMonoOn c (Ioo 0 1)) (a : ℝ) :
    StrictMonoOn (blend c a) (Ioo 0 1) := by
  intro s hs s' hs' hss'
  have h0 := cutoff_nonneg a
  have h1 := cutoff_le_one a
  have hc := hmono hs hs' hss'
  unfold blend
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; linarith
  · have : cutoff a * s < cutoff a * s' := mul_lt_mul_of_pos_left hss' h
    have : (1 - cutoff a) * c s ≤ (1 - cutoff a) * c s' :=
      mul_le_mul_of_nonneg_left hc.le (sub_nonneg.2 h1)
    linarith

/-- The maps of the family map the open interval onto itself. -/
theorem surjOn_blend (hcont : ContinuousOn c (Ioo 0 1)) (hmono : StrictMonoOn c (Ioo 0 1))
    (hsurj : SurjOn c (Ioo 0 1) (Ioo 0 1)) (a : ℝ) :
    SurjOn (blend c a) (Ioo 0 1) (Ioo 0 1) := by
  intro y hy
  have h0 := cutoff_nonneg a
  have h1 := cutoff_le_one a
  obtain ⟨u₁, hu₁, hcu₁⟩ := hsurj (show y / 2 ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  obtain ⟨u₂, hu₂, hcu₂⟩ := hsurj (show (1 + y) / 2 ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  set s₁ := min u₁ (y / 2) with hs₁
  set s₂ := max u₂ ((1 + y) / 2) with hs₂
  have hs₁mem : s₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hu₁.1 (by linarith [hy.1]), (min_le_left _ _).trans_lt hu₁.2⟩
  have hs₂mem : s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu₂.1.trans_le (le_max_left _ _), max_lt hu₂.2 (by linarith [hy.2])⟩
  have hc₁ : c s₁ ≤ y / 2 := hcu₁ ▸ hmono.monotoneOn hs₁mem hu₁ (min_le_left _ _)
  have hc₂ : (1 + y) / 2 ≤ c s₂ := hcu₂ ▸ hmono.monotoneOn hu₂ hs₂mem (le_max_left _ _)
  have hb₁ : blend c a s₁ < y := by
    unfold blend
    have : cutoff a * s₁ ≤ cutoff a * (y / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) h0
    have : (1 - cutoff a) * c s₁ ≤ (1 - cutoff a) * (y / 2) :=
      mul_le_mul_of_nonneg_left hc₁ (sub_nonneg.2 h1)
    linarith [hy.1]
  have hb₂ : y < blend c a s₂ := by
    unfold blend
    have : cutoff a * ((1 + y) / 2) ≤ cutoff a * s₂ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) h0
    have : (1 - cutoff a) * ((1 + y) / 2) ≤ (1 - cutoff a) * c s₂ :=
      mul_le_mul_of_nonneg_left hc₂ (sub_nonneg.2 h1)
    linarith [hy.2]
  have hle : s₁ ≤ s₂ := by
    by_contra hlt
    push Not at hlt
    have := (strictMonoOn_blend hmono a) hs₂mem hs₁mem hlt
    linarith
  have hsub : Icc s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hs₁mem.1.trans_le hx.1, hx.2.trans_lt hs₂mem.2⟩
  have hcontb : ContinuousOn (blend c a) (Icc s₁ s₂) := by
    unfold blend
    exact (continuousOn_const.mul (hcont.mono hsub)).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hle hcontb ⟨hb₁.le, hb₂.le⟩
  exact ⟨s, hsub hs, hsy⟩

/-! ### The plane maps -/

/-- The strip of the plane above and below the open side `0`. -/
def strip : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ p 0 < 1}

/-- The coordinates of the plane are smooth. -/
theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i :=
  contDiff_euclidean.1 contDiff_id i

/-- The strip is open. -/
theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const (contDiff_coord 0).continuous).inter
    (isOpen_lt (contDiff_coord 0).continuous continuous_const)

/-- The coordinates of the strip adapted to the parabolas through the two ends of the side:
the first coordinate and the parameter of the parabola through the point. -/
def toParabola (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, p 1 / (p 0 * (1 - p 0))]

/-- The point of the strip with given first coordinate on the parabola of a given parameter. -/
def ofParabola (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0, q 1 * (q 0 * (1 - q 0))]

/-- The map which keeps the parameter of the parabola and moves the first coordinate by the
family of maps of the interval. -/
def slide (c : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[blend c (q 1) (q 0), q 1]

/-- The first parabola coordinate. -/
@[simp] theorem toParabola_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : toParabola p 0 = p 0 := rfl

/-- The second parabola coordinate. -/
@[simp] theorem toParabola_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    toParabola p 1 = p 1 / (p 0 * (1 - p 0)) := rfl

/-- The first coordinate of a point given by its parabola coordinates. -/
@[simp] theorem ofParabola_apply_zero (q : EuclideanSpace ℝ (Fin 2)) : ofParabola q 0 = q 0 := rfl

/-- The second coordinate of a point given by its parabola coordinates. -/
@[simp] theorem ofParabola_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    ofParabola q 1 = q 1 * (q 0 * (1 - q 0)) := rfl

/-- The first coordinate of the slide. -/
@[simp] theorem slide_apply_zero (c : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    slide c q 0 = blend c (q 1) (q 0) := rfl

/-- The second coordinate of the slide. -/
@[simp] theorem slide_apply_one (c : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    slide c q 1 = q 1 := rfl

/-- Two points of the plane with the same coordinates are equal. -/
theorem ext_coord {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- On the strip the product `s (1 - s)` of the first coordinate is positive. -/
theorem mul_one_sub_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) :
    0 < p 0 * (1 - p 0) :=
  mul_pos hp.1 (sub_pos.2 hp.2)

/-- The parabola coordinates of a point of the strip give the point back. -/
theorem ofParabola_toParabola {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) :
    ofParabola (toParabola p) = p := by
  have h := (mul_one_sub_pos hp).ne'
  refine ext_coord rfl ?_
  simp only [ofParabola_apply_one, toParabola_apply_one, toParabola_apply_zero]
  exact div_mul_cancel₀ _ h

/-- The parabola coordinates of the point with given parabola coordinates. -/
theorem toParabola_ofParabola {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    toParabola (ofParabola q) = q := by
  have h := (mul_one_sub_pos hq).ne'
  refine ext_coord rfl ?_
  simp only [ofParabola_apply_one, toParabola_apply_one, ofParabola_apply_zero]
  exact mul_div_cancel_right₀ _ h

/-- The parabola coordinates keep the strip. -/
theorem toParabola_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) : toParabola p ∈ strip :=
  hp

/-- The points with parabola coordinates in the strip lie in the strip. -/
theorem ofParabola_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) : ofParabola q ∈ strip :=
  hq

/-- The slide keeps the strip. -/
theorem slide_mem (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ strip) : slide c q ∈ strip :=
  blend_mem hmaps (q 1) hq

/-- The parabola coordinates are smooth on the strip. -/
theorem contDiffOn_toParabola : ContDiffOn ℝ ∞ toParabola strip := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_coord 0).contDiffOn
  · exact (contDiff_coord 1).contDiffOn.div
      ((contDiff_coord 0).mul (contDiff_const.sub (contDiff_coord 0))).contDiffOn
      fun p hp => (mul_one_sub_pos hp).ne'

/-- The inverse of the parabola coordinates is smooth. -/
theorem contDiff_ofParabola : ContDiff ℝ ∞ ofParabola := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_coord 0
  · exact (contDiff_coord 1).mul ((contDiff_coord 0).mul (contDiff_const.sub (contDiff_coord 0)))

/-- The slide is smooth on the strip. -/
theorem contDiffOn_slide (hc : ContDiffOn ℝ ∞ c (Ioo 0 1)) : ContDiffOn ℝ ∞ (slide c) strip := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => c (q 0)) strip :=
      hc.comp (contDiff_coord 0).contDiffOn fun q hq => hq
    have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => cutoff (q 1) :=
      contDiff_cutoff.comp (contDiff_coord 1)
    exact ((contDiff_const.sub h2).contDiffOn.mul h1).add (h2.mul (contDiff_coord 0)).contDiffOn
  · exact (contDiff_coord 1).contDiffOn

/-! ### Jacobians -/

/-- The determinant of an endomorphism of the plane, in the standard basis. -/
theorem det_eq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The coordinates of the derivative of a map of the plane along a vector are the derivatives
of the coordinates of the map along the line of that vector. -/
theorem hasDerivAt_coord_line {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f L p) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasDerivAt (fun τ : ℝ => f (p + τ • v) i) (L v i) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt f L (p + (0 : ℝ) • v) := by simpa using hf
  have h3 : HasDerivAt (fun τ : ℝ => f (p + τ • v)) (L v) 0 := h2.comp_hasDerivAt (0 : ℝ) h1
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3

/-- The first coordinate along the first axis. -/
@[simp] theorem add_smul_single_zero_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (p + τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = p 0 + τ := by simp

/-- The second coordinate along the first axis. -/
@[simp] theorem add_smul_single_zero_apply_one (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (p + τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = p 1 := by simp

/-- The first coordinate along the second axis. -/
@[simp] theorem add_smul_single_one_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (p + τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = p 0 := by simp

/-- The second coordinate along the second axis. -/
@[simp] theorem add_smul_single_one_apply_one (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (p + τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = p 1 + τ := by simp

/-- The Jacobian of a map of the plane whose first coordinate does not depend on the second
variable, to first order. -/
theorem det_fderiv_of_upper {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f p) {a d : ℝ}
    (h00 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 0 1) 0) a 0)
    (h01 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 1 1) 0) 0 0)
    (h11 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 1 1) 1) d 0) :
    (fderiv ℝ f p).det = a * d := by
  have e00 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 0 1) 0).unique h00
  have e01 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 1 1) 0).unique h01
  have e11 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 1 1) 1).unique h11
  rw [det_eq, e00, e01, e11]
  ring

/-- The Jacobian of a map of the plane whose second coordinate does not depend on the first
variable, to first order. -/
theorem det_fderiv_of_lower {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f p) {a d : ℝ}
    (h00 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 0 1) 0) a 0)
    (h10 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 0 1) 1) 0 0)
    (h11 : HasDerivAt (fun τ : ℝ => f (p + τ • EuclideanSpace.single 1 1) 1) d 0) :
    (fderiv ℝ f p).det = a * d := by
  have e00 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 0 1) 0).unique h00
  have e10 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 0 1) 1).unique h10
  have e11 := (hasDerivAt_coord_line hf.hasFDerivAt (EuclideanSpace.single 1 1) 1).unique h11
  rw [det_eq, e00, e10, e11]
  ring

/-- The parabola coordinates are differentiable on the strip. -/
theorem differentiableAt_toParabola {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) :
    DifferentiableAt ℝ toParabola p :=
  (contDiffOn_toParabola.contDiffAt (isOpen_strip.mem_nhds hp)).differentiableAt (by simp)

/-- The slide is differentiable on the strip. -/
theorem differentiableAt_slide (hc : ContDiffOn ℝ ∞ c (Ioo 0 1)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ strip) : DifferentiableAt ℝ (slide c) q :=
  ((contDiffOn_slide hc).contDiffAt (isOpen_strip.mem_nhds hq)).differentiableAt (by simp)

/-- The inverse of the parabola coordinates is differentiable. -/
theorem differentiableAt_ofParabola (q : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ ofParabola q :=
  contDiff_ofParabola.contDiffAt.differentiableAt (by simp)

/-- The Jacobian of the parabola coordinates. -/
theorem det_fderiv_toParabola {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) :
    (fderiv ℝ toParabola p).det = 1 * (1 / (p 0 * (1 - p 0))) := by
  refine det_fderiv_of_upper (differentiableAt_toParabola hp) ?_ ?_ ?_
  · simp only [toParabola_apply_zero, add_smul_single_zero_apply_zero]
    exact (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  · simp only [toParabola_apply_zero, add_smul_single_one_apply_zero]
    exact hasDerivAt_const (0 : ℝ) (p 0)
  · simp only [toParabola_apply_one, add_smul_single_one_apply_zero,
      add_smul_single_one_apply_one]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).div_const _

/-- The Jacobian of the inverse of the parabola coordinates. -/
theorem det_fderiv_ofParabola (q : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ ofParabola q).det = 1 * (1 * (q 0 * (1 - q 0))) := by
  refine det_fderiv_of_upper (differentiableAt_ofParabola q) ?_ ?_ ?_
  · simp only [ofParabola_apply_zero, add_smul_single_zero_apply_zero]
    exact (hasDerivAt_id (0 : ℝ)).const_add (q 0)
  · simp only [ofParabola_apply_zero, add_smul_single_one_apply_zero]
    exact hasDerivAt_const (0 : ℝ) (q 0)
  · simp only [ofParabola_apply_one, add_smul_single_one_apply_zero,
      add_smul_single_one_apply_one]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).mul_const _

/-- The Jacobian of the slide. -/
theorem det_fderiv_slide (hc : ContDiffOn ℝ ∞ c (Ioo 0 1)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ strip) :
    (fderiv ℝ (slide c) q).det =
      ((1 - cutoff (q 1)) * (deriv c (q 0) * 1) + cutoff (q 1) * 1) * 1 := by
  have hcd : HasDerivAt c (deriv c (q 0)) (q 0 + 0) := by
    rw [add_zero]
    exact ((hc.contDiffAt (isOpen_Ioo.mem_nhds hq)).differentiableAt (by simp)).hasDerivAt
  refine det_fderiv_of_lower (differentiableAt_slide hc hq) ?_ ?_ ?_
  · simp only [slide_apply_zero, add_smul_single_zero_apply_zero, add_smul_single_zero_apply_one]
    unfold blend
    have h1 : HasDerivAt (fun τ : ℝ => q 0 + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    exact ((hcd.comp (0 : ℝ) h1).const_mul _).add (h1.const_mul _)
  · simp only [slide_apply_one, add_smul_single_zero_apply_one]
    exact hasDerivAt_const (0 : ℝ) (q 1)
  · simp only [slide_apply_one, add_smul_single_one_apply_one]
    exact (hasDerivAt_id (0 : ℝ)).const_add (q 1)

/-- The Jacobian of the slide is positive on the strip. -/
theorem det_fderiv_slide_pos (hc : ContDiffOn ℝ ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    0 < (fderiv ℝ (slide c) q).det := by
  rw [det_fderiv_slide hc hq]
  have h0 := cutoff_nonneg (q 1)
  have h1 := cutoff_le_one (q 1)
  have hd := hc' (q 0) hq
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    linarith
  · have := mul_nonneg (sub_nonneg.2 h1) hd.le
    linarith

/-! ### The extension in the plane -/

/-- The part of the plane above the parabola of parameter `1 / 3`. -/
def far : Set (EuclideanSpace ℝ (Fin 2)) := {p | 1 / 3 * (p 0 * (1 - p 0)) < p 1}

/-- The part of the plane above the parabola of parameter `1 / 3` is open. -/
theorem isOpen_far : IsOpen far :=
  isOpen_lt (continuous_const.mul ((contDiff_coord 0).continuous.mul
    (continuous_const.sub (contDiff_coord 0).continuous))) (contDiff_coord 1).continuous

open Classical in
/-- The extension in the plane: on the strip every parabola through the two ends of the side
is kept and its points are moved by the family of maps of the interval; the other points are
fixed. -/
def planeMap (c : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if p ∈ strip then ofParabola (slide c (toParabola p)) else p

/-- The extension on the strip. -/
theorem planeMap_of_mem (c : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) :
    planeMap c p = ofParabola (slide c (toParabola p)) :=
  if_pos hp

/-- The extension fixes the points outside the strip. -/
theorem planeMap_of_notMem (c : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ strip) :
    planeMap c p = p :=
  if_neg hp

/-- Above the parabola of parameter `1 / 3` the extension is the identity. -/
theorem planeMap_of_far (c : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ far) :
    planeMap c p = p := by
  by_cases hs : p ∈ strip
  · rw [planeMap_of_mem c hs]
    have hpos := mul_one_sub_pos hs
    have ha : 1 / 3 ≤ toParabola p 1 := by
      rw [toParabola_apply_one, le_div_iff₀ hpos]
      exact hp.le
    have h : slide c (toParabola p) = toParabola p := ext_coord (blend_of_ge c ha _) rfl
    rw [h, ofParabola_toParabola hs]
  · exact planeMap_of_notMem c hs

/-- The extension keeps the strip. -/
theorem planeMap_mem_strip (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip) : planeMap c p ∈ strip := by
  rw [planeMap_of_mem c hp]
  exact ofParabola_mem (slide_mem hmaps (toParabola_mem hp))

/-- The extension is injective. -/
theorem injective_planeMap (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    (hmono : StrictMonoOn c (Ioo 0 1)) : Function.Injective (planeMap c) := by
  intro p₁ p₂ h
  by_cases h₁ : p₁ ∈ strip <;> by_cases h₂ : p₂ ∈ strip
  · rw [planeMap_of_mem c h₁, planeMap_of_mem c h₂] at h
    have hq₁ := slide_mem hmaps (toParabola_mem h₁)
    have hq₂ := slide_mem hmaps (toParabola_mem h₂)
    have h' : slide c (toParabola p₁) = slide c (toParabola p₂) := by
      rw [← toParabola_ofParabola hq₁, ← toParabola_ofParabola hq₂, h]
    have e1 : toParabola p₁ 1 = toParabola p₂ 1 := congrArg (fun q => q 1) h'
    have e0 : blend c (toParabola p₁ 1) (toParabola p₁ 0) =
        blend c (toParabola p₂ 1) (toParabola p₂ 0) := congrArg (fun q => q 0) h'
    rw [← e1] at e0
    have e0' : toParabola p₁ 0 = toParabola p₂ 0 :=
      (strictMonoOn_blend hmono _).injOn (toParabola_mem h₁) (toParabola_mem h₂) e0
    rw [← ofParabola_toParabola h₁, ← ofParabola_toParabola h₂, ext_coord e0' e1]
  · exfalso
    have := planeMap_mem_strip hmaps h₁
    rw [h, planeMap_of_notMem c h₂] at this
    exact h₂ this
  · exfalso
    have := planeMap_mem_strip hmaps h₂
    rw [← h, planeMap_of_notMem c h₁] at this
    exact h₁ this
  · rwa [planeMap_of_notMem c h₁, planeMap_of_notMem c h₂] at h

/-- The extension is smooth on the union of the strip and of the part above the parabola of
parameter `1 / 3`. -/
theorem contDiffOn_planeMap (hc : ContDiffOn ℝ ∞ c (Ioo 0 1)) :
    ContDiffOn ℝ ∞ (planeMap c) (strip ∪ far) := by
  refine ContDiffOn.union_of_isOpen ?_ ?_ isOpen_strip isOpen_far
  · have h : ContDiffOn ℝ ∞ (ofParabola ∘ slide c ∘ toParabola) strip :=
      contDiff_ofParabola.comp_contDiffOn
        ((contDiffOn_slide hc).comp contDiffOn_toParabola fun p hp => toParabola_mem hp)
    exact h.congr fun p hp => planeMap_of_mem c hp
  · exact contDiffOn_id.congr fun p hp => planeMap_of_far c hp

/-- The determinant of a composite of endomorphisms. -/
theorem det_comp_eq (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (A.comp B).det = A.det * B.det := by
  exact LinearMap.det_comp (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The extension has positive Jacobian. -/
theorem det_fderiv_planeMap_pos (hc : ContDiffOn ℝ ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s) (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip ∪ far) :
    0 < (fderiv ℝ (planeMap c) p).det := by
  rcases hp with hp | hp
  · have heq : planeMap c =ᶠ[𝓝 p] ofParabola ∘ slide c ∘ toParabola := by
      filter_upwards [isOpen_strip.mem_nhds hp] with x hx using planeMap_of_mem c hx
    have hq := toParabola_mem hp
    rw [heq.fderiv_eq, fderiv_comp p (differentiableAt_ofParabola _)
      ((differentiableAt_slide hc hq).comp p (differentiableAt_toParabola hp)),
      fderiv_comp p (differentiableAt_slide hc hq) (differentiableAt_toParabola hp),
      det_comp_eq, det_comp_eq, det_fderiv_ofParabola, det_fderiv_toParabola hp]
    have h1 := det_fderiv_slide_pos hc hc' hq
    have h2 := mul_one_sub_pos (slide_mem hmaps hq)
    have h3 := mul_one_sub_pos hp
    exact mul_pos (mul_pos one_pos (mul_pos one_pos h2))
      (mul_pos h1 (mul_pos one_pos (one_div_pos.2 h3)))
  · have heq : planeMap c =ᶠ[𝓝 p] id := by
      filter_upwards [isOpen_far.mem_nhds hp] with x hx using planeMap_of_far c hx
    rw [heq.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
    exact one_pos

/-- The extension is a local homeomorphism at the points of the strip and of the part above the
parabola of parameter `1 / 3`: it maps the neighbourhoods of such a point onto neighbourhoods
of its image. -/
theorem map_nhds_planeMap (hc : ContDiffOn ℝ ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s) (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ strip ∪ far) :
    Filter.map (planeMap c) (𝓝 p) = 𝓝 (planeMap c p) := by
  have hU : IsOpen (strip ∪ far) := isOpen_strip.union isOpen_far
  have hs : HasStrictFDerivAt (planeMap c) (fderiv ℝ (planeMap c) p) p :=
    ((contDiffOn_planeMap hc).contDiffAt (hU.mem_nhds hp)).hasStrictFDerivAt (by simp)
  have hdet : (fderiv ℝ (planeMap c) p).det ≠ 0 :=
    (det_fderiv_planeMap_pos hc hc' hmaps hp).ne'
  have hs' : HasStrictFDerivAt (planeMap c)
      (((fderiv ℝ (planeMap c) p).toContinuousLinearEquivOfDetNeZero hdet :
        EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hs
  exact hs'.map_nhds_eq_of_equiv

/-! ### The plane triangle -/

/-- The points of the plane triangle without its vertices. -/
theorem mem_planeTriangle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    planeToTriangle p ∈ idealTriangle ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 ∧ p 0 + p 1 ≠ 0 ∧ p 0 ≠ 1 ∧ p 1 ≠ 1 := by
  rw [mem_idealTriangle_iff]
  constructor
  · rintro ⟨h0, -, hn⟩
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have n0 := hn 0
    have n1 := hn 1
    have n2 := hn 2
    rw [planeToTriangle_apply_zero] at a0 n0
    rw [planeToTriangle_apply_one] at a1 n1
    rw [planeToTriangle_apply_two] at a2 n2
    exact ⟨a1, a2, by linarith, fun h => n0 (by linarith), n1, n2⟩
  · rintro ⟨h0, h1, hs, hn, n1, n2⟩
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i
      · show 0 ≤ planeToTriangle p 0
        rw [planeToTriangle_apply_zero]
        linarith
      · exact h0
      · exact h1
    · rw [planeToTriangle_apply_zero, planeToTriangle_apply_one, planeToTriangle_apply_two]
      ring
    · fin_cases i
      · show planeToTriangle p 0 ≠ 1
        rw [planeToTriangle_apply_zero]
        intro h
        exact hn (by linarith)
      · exact n1
      · exact n2

/-- The plane triangle lies in the union of the strip and of the part above the parabola of
parameter `1 / 3`. -/
theorem planeTriangle_subset : planeToTriangle ⁻¹' idealTriangle ⊆ strip ∪ far := by
  intro p hp
  obtain ⟨h0, h1, hs, hn, n1, -⟩ := mem_planeTriangle_iff.1 hp
  rcases eq_or_lt_of_le h0 with h | h
  · right
    have h1' : 0 < p 1 := lt_of_le_of_ne h1 fun h' => hn (by rw [← h, ← h', add_zero])
    show 1 / 3 * (p 0 * (1 - p 0)) < p 1
    rw [← h]
    simpa using h1'
  · left
    exact ⟨h, lt_of_le_of_ne (by linarith) n1⟩

/-- The points of the parabolas of parameters between `0` and `1 / 3` lie in the plane
triangle. -/
theorem ofParabola_mem_planeTriangle {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip)
    (h0 : 0 ≤ q 1) (h1 : q 1 ≤ 1 / 3) : planeToTriangle (ofParabola q) ∈ idealTriangle := by
  have hpos := mul_one_sub_pos hq
  have hb : q 1 * (q 0 * (1 - q 0)) ≤ 1 / 3 * (1 - q 0) := by
    have h2 : q 0 * (1 - q 0) ≤ 1 * (1 - q 0) :=
      mul_le_mul_of_nonneg_right hq.2.le (by linarith [hq.2])
    have h3 : q 1 * (q 0 * (1 - q 0)) ≤ 1 / 3 * (q 0 * (1 - q 0)) :=
      mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
  have hnn : 0 ≤ q 1 * (q 0 * (1 - q 0)) := mul_nonneg h0 hpos.le
  rw [mem_planeTriangle_iff]
  simp only [ofParabola_apply_zero, ofParabola_apply_one]
  refine ⟨hq.1.le, hnn, by linarith [hq.2], fun h => ?_, hq.2.ne, fun h => ?_⟩
  · linarith [hq.1]
  · linarith [hq.1, hq.2]

/-- The extension maps the plane triangle into itself. -/
theorem planeMap_mem_planeTriangle (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeMap c p) ∈ idealTriangle := by
  by_cases hf : p ∈ far
  · rwa [planeMap_of_far c hf]
  have hs : p ∈ strip := (planeTriangle_subset hp).resolve_right hf
  obtain ⟨-, h1, -, -, -, -⟩ := mem_planeTriangle_iff.1 hp
  have hpos := mul_one_sub_pos hs
  have ha0 : 0 ≤ toParabola p 1 := div_nonneg h1 hpos.le
  have ha1 : toParabola p 1 ≤ 1 / 3 := by
    rw [toParabola_apply_one, div_le_iff₀ hpos]
    exact not_lt.1 hf
  rw [planeMap_of_mem c hs]
  exact ofParabola_mem_planeTriangle (slide_mem hmaps (toParabola_mem hs)) ha0 ha1

/-- Every point of the plane triangle is the image under the extension of a point of the plane
triangle. -/
theorem exists_planeMap_eq (hcont : ContinuousOn c (Ioo 0 1)) (hmono : StrictMonoOn c (Ioo 0 1))
    (hsurj : SurjOn c (Ioo 0 1) (Ioo 0 1)) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : planeToTriangle y ∈ idealTriangle) :
    ∃ x, planeToTriangle x ∈ idealTriangle ∧ planeMap c x = y := by
  by_cases hf : y ∈ far
  · exact ⟨y, hy, planeMap_of_far c hf⟩
  have hs : y ∈ strip := (planeTriangle_subset hy).resolve_right hf
  obtain ⟨-, h1, -, -, -, -⟩ := mem_planeTriangle_iff.1 hy
  have hpos := mul_one_sub_pos hs
  have ha0 : 0 ≤ toParabola y 1 := div_nonneg h1 hpos.le
  have ha1 : toParabola y 1 ≤ 1 / 3 := by
    rw [toParabola_apply_one, div_le_iff₀ hpos]
    exact not_lt.1 hf
  obtain ⟨s, hs', hbs⟩ := surjOn_blend hcont hmono hsurj (toParabola y 1)
    (show toParabola y 0 ∈ Ioo (0 : ℝ) 1 from hs)
  have hqs : (!₂[s, toParabola y 1] : EuclideanSpace ℝ (Fin 2)) ∈ strip := hs'
  refine ⟨ofParabola !₂[s, toParabola y 1], ofParabola_mem_planeTriangle hqs ha0 ha1, ?_⟩
  rw [planeMap_of_mem c (ofParabola_mem hqs), toParabola_ofParabola hqs]
  have h : slide c !₂[s, toParabola y 1] = toParabola y := ext_coord hbs rfl
  rw [h, ofParabola_toParabola hs]

/-- On the side `0` the extension is the given map, in the parameter of the side. -/
theorem planeMap_side (c : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    planeMap c !₂[s, 0] = !₂[c s, 0] := by
  have hp : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strip := hs
  rw [planeMap_of_mem c hp]
  refine ext_coord ?_ ?_
  · show blend c (0 / (s * (1 - s))) s = c s
    rw [zero_div]
    exact blend_of_le c (by norm_num) s
  · show 0 / (s * (1 - s)) * (_ * (1 - _)) = 0
    rw [zero_div, zero_mul]

/-! ### The extension as a homeomorphism of the ideal triangle -/

/-- The plane coordinates of a point of the ideal triangle lie in the plane triangle. -/
theorem triangleToPlane_mem (x : idealTriangle) :
    planeToTriangle (triangleToPlane x) ∈ idealTriangle := by
  rw [planeToTriangle_triangleToPlane x.2]
  exact x.2

/-- The extension, read on the ideal triangle. -/
def triangleMap (c : ℝ → ℝ) (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1)) (x : idealTriangle) :
    idealTriangle :=
  ⟨planeToTriangle (planeMap c (triangleToPlane x)),
    planeMap_mem_planeTriangle hmaps (triangleToPlane_mem x)⟩

/-- The extension of the ideal triangle, read in the plane, is the extension in the plane. -/
theorem triangleToPlane_triangleMap (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1)) (x : idealTriangle) :
    triangleToPlane (triangleMap c hmaps x) = planeMap c (triangleToPlane x) :=
  triangleToPlane_planeToTriangle _

/-- The extension is a homeomorphism of the ideal triangle: a continuous bijection which, by
the inverse function theorem in the plane, is open. -/
theorem isHomeomorph_triangleMap (hc : ContDiffOn ℝ ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s) (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    (hsurj : SurjOn c (Ioo 0 1) (Ioo 0 1)) : IsHomeomorph (triangleMap c hmaps) := by
  have hmono : StrictMonoOn c (Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hc.continuousOn fun x hx =>
      hc' x (interior_subset hx)
  have hinj : Function.Injective (triangleMap c hmaps) := by
    intro x y h
    have h1 : triangleToPlane x = triangleToPlane y :=
      injective_planeMap hmaps hmono (by
        rw [← triangleToPlane_triangleMap hmaps, ← triangleToPlane_triangleMap hmaps, h])
    apply Subtype.ext
    rw [← planeToTriangle_triangleToPlane x.2, ← planeToTriangle_triangleToPlane y.2, h1]
  refine ⟨?_, ?_, hinj, ?_⟩
  · -- continuity
    refine Continuous.subtype_mk (continuous_planeToTriangle.comp
      ((contDiffOn_planeMap hc).continuousOn.comp_continuous
        (continuous_triangleToPlane.comp continuous_subtype_val)
        fun x => planeTriangle_subset (triangleToPlane_mem x))) _
  · -- openness
    intro O hO
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
    refine isOpen_induced_iff.2 ⟨triangleToPlane ⁻¹'
      (planeMap c '' (planeToTriangle ⁻¹' V ∩ (strip ∪ far))), ?_, ?_⟩
    · refine (isOpen_iff_mem_nhds.2 ?_).preimage continuous_triangleToPlane
      rintro _ ⟨x, ⟨hxV, hxU⟩, rfl⟩
      rw [← map_nhds_planeMap hc hc' hmaps hxU]
      exact Filter.image_mem_map (((hV.preimage continuous_planeToTriangle).inter
        (isOpen_strip.union isOpen_far)).mem_nhds ⟨hxV, hxU⟩)
    · ext y
      constructor
      · rintro ⟨p, ⟨hpV, -⟩, hpy⟩
        obtain ⟨p', hp', hp'y⟩ := exists_planeMap_eq hc.continuousOn hmono hsurj
          (triangleToPlane_mem y)
        obtain rfl : p = p' := injective_planeMap hmaps hmono (hpy.trans hp'y.symm)
        refine ⟨⟨planeToTriangle p, hp'⟩, hpV, Subtype.ext ?_⟩
        show planeToTriangle (planeMap c (triangleToPlane (planeToTriangle p))) = y
        rw [triangleToPlane_planeToTriangle, hpy, planeToTriangle_triangleToPlane y.2]
      · rintro ⟨x, hxV, rfl⟩
        refine ⟨triangleToPlane x, ⟨?_, planeTriangle_subset (triangleToPlane_mem x)⟩,
          (triangleToPlane_triangleMap hmaps x).symm⟩
        show planeToTriangle (triangleToPlane x) ∈ V
        rw [planeToTriangle_triangleToPlane x.2]
        exact hxV
  · -- surjectivity
    intro y
    obtain ⟨p, hp, hpy⟩ := exists_planeMap_eq hc.continuousOn hmono hsurj (triangleToPlane_mem y)
    refine ⟨⟨planeToTriangle p, hp⟩, Subtype.ext ?_⟩
    show planeToTriangle (planeMap c (triangleToPlane (planeToTriangle p))) = y
    rw [triangleToPlane_planeToTriangle, hpy, planeToTriangle_triangleToPlane y.2]

end SideExtension

open SideExtension in
/-- **Side extension.**  Let `c` be an increasing diffeomorphism of the open interval `(0, 1)`:
a smooth map with positive derivative of the interval onto itself.  Then there is a
homeomorphism `β` of the ideal triangle which is `c` on the side `0`, in the parameter
`x ↦ x 1` of that side, and the identity on a neighbourhood of the sides `1` and `2`.  Read in
the plane, `β` is a map `g` which is smooth with positive Jacobian on an open set containing
the plane triangle without its vertices, and which is the identity on an open set containing
the sides `1` and `2`. -/
theorem exists_homeomorph_idealTriangle_of_side {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv c s) (hmaps : MapsTo c (Ioo 0 1) (Ioo 0 1))
    (hsurj : SurjOn c (Ioo 0 1) (Ioo 0 1)) :
    ∃ (β : idealTriangle ≃ₜ idealTriangle)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (U N : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U ∧ planeToTriangle ⁻¹' idealTriangle ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ p ∈ U, 0 < (fderiv ℝ g p).det) ∧
      (∀ x : idealTriangle, triangleToPlane (β x) = g (triangleToPlane x)) ∧
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) 2 = 0 →
        ((β x : idealTriangle) : Fin 3 → ℝ) 2 = 0 ∧
          ((β x : idealTriangle) : Fin 3 → ℝ) 1 = c ((x : Fin 3 → ℝ) 1)) ∧
      IsOpen N ∧ N ⊆ U ∧ (∀ p ∈ N, g p = p) ∧
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 →
        triangleToPlane x ∈ N) ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β x = x := by
  have hhom := isHomeomorph_triangleMap hc hc' hmaps hsurj
  have hfar : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 →
      triangleToPlane x ∈ far := by
    intro x hx
    have hsum := idealTriangle_sum x.2 0
    simp only [zero_add] at hsum
    have h2 := idealTriangle_lt_one x.2 2
    have h1 := idealTriangle_lt_one x.2 1
    have hn1 := idealTriangle_nonneg x.2 1
    have hn2 := idealTriangle_nonneg x.2 2
    show 1 / 3 * ((x : Fin 3 → ℝ) 1 * (1 - (x : Fin 3 → ℝ) 1)) < (x : Fin 3 → ℝ) 2
    rcases hx with h | h
    · have e : (x : Fin 3 → ℝ) 2 = 1 - (x : Fin 3 → ℝ) 1 := by linarith
      have hpos : 0 < 1 - (x : Fin 3 → ℝ) 1 := by linarith
      rw [e]
      nlinarith [mul_nonneg hn1 hpos.le]
    · have e : (x : Fin 3 → ℝ) 2 = 1 - (x : Fin 3 → ℝ) 0 := by linarith
      have h0 := idealTriangle_lt_one x.2 0
      rw [h]
      linarith
  refine ⟨hhom.homeomorph _, planeMap c, strip ∪ far, far, isOpen_strip.union isOpen_far,
    planeTriangle_subset, contDiffOn_planeMap hc,
    fun p hp => det_fderiv_planeMap_pos hc hc' hmaps hp,
    fun x => triangleToPlane_triangleMap hmaps x, fun x hx => ?_, isOpen_far,
    subset_union_right, fun p hp => planeMap_of_far c hp, hfar, fun x hx => ?_⟩
  · obtain ⟨h0, h1⟩ := idealTriangle_pos_of_side x.2 (k := 0) hx
    have hsum := idealTriangle_sum x.2 0
    simp only [zero_add] at hsum h1
    have hs : (x : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have hp : triangleToPlane x = !₂[(x : Fin 3 → ℝ) 1, 0] :=
      ext_coord rfl hx
    have hg : planeMap c (triangleToPlane x) = !₂[c ((x : Fin 3 → ℝ) 1), 0] := by
      rw [hp, planeMap_side c hs]
    have e : ((hhom.homeomorph _ x : idealTriangle) : Fin 3 → ℝ) =
        planeToTriangle (planeMap c (triangleToPlane x)) := rfl
    rw [e, hg]
    exact ⟨rfl, rfl⟩
  · apply Subtype.ext
    show planeToTriangle (planeMap c (triangleToPlane x)) = x
    rw [planeMap_of_far c (hfar x hx), planeToTriangle_triangleToPlane x.2]

end Surface
