/-
The transformation of covectors by a small family of hypersurfaces.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Profile

/-!
# The transformation of a small profile

For a small profile `χ` the relation `MicrolocalSheaf.Transforms χ p` is, on non-zero covectors,
the graph of a bijection `forward χ` with inverse `backward χ`, smooth in the parameter as well.
It preserves `ξ dx`, and its time covariable is `a ∂ₚρ`.

## Main statements

* `IsSmallProfile.transforms_iff_forward`, `IsSmallProfile.transforms_iff_backward`.
* `IsSmallProfile.contDiffOn_forward`, `IsSmallProfile.contDiffOn_backward`.
* `IsSmallProfile.inner_fderiv_forward`: `ζ · dz = ξ · dx + a ∂ₚχ dp`.
-/

open Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The height in the radial equation of the forward transformation at `(p, x, ξ)`. -/
def forwardHeight (χ : P × E × E → ℝ) (q : P × E × E) (w : E) : ℝ := χ (q.1, q.2.1, w)

/-- The shift in the radial equation of the forward transformation. -/
def forwardShift (χ : P × E × E → ℝ) (q : P × E × E) (w : E) : E :=
  (1 / 2 : ℝ) • (gradFib χ (q.1, q.2.1, w) - gradBase χ (q.1, q.2.1, w))

/-- The height in the radial equation of the backward transformation at `(p, z, ζ)`. -/
def backwardHeight (χ : P × E × E → ℝ) (q : P × E × E) (w : E) : ℝ := χ (q.1, q.2.1 - w, w)

/-- The shift in the radial equation of the backward transformation. -/
def backwardShift (χ : P × E × E → ℝ) (q : P × E × E) (w : E) : E :=
  (1 / 2 : ℝ) • gradFib χ (q.1, q.2.1 - w, w)

/-- The displacement `z - x` determined by `(p, x, ξ)`. -/
def forwardDisp (χ : P × E × E → ℝ) (q : P × E × E) : E :=
  Classical.epsilon fun w =>
    radialStep (forwardHeight χ q w) (forwardShift χ q w) (direction q.2.2) = w

/-- The factor of the normal determined by `(p, x, ξ)`. -/
def forwardScale (χ : P × E × E → ℝ) (q : P × E × E) : ℝ :=
  ‖q.2.2‖ / (2 * radialRoot (forwardHeight χ q (forwardDisp χ q))
    (forwardShift χ q (forwardDisp χ q)) (direction q.2.2))

/-- The transform `(z, ζ)` of `(p, x, ξ)`. -/
def forward (χ : P × E × E → ℝ) (q : P × E × E) : E × E :=
  (q.2.1 + forwardDisp χ q,
    q.2.2 - forwardScale χ q • gradBase χ (q.1, q.2.1, forwardDisp χ q))

/-- The displacement `z - x` determined by `(p, z, ζ)`. -/
def backwardDisp (χ : P × E × E → ℝ) (q : P × E × E) : E :=
  Classical.epsilon fun w =>
    radialStep (backwardHeight χ q w) (backwardShift χ q w) (direction q.2.2) = w

/-- The factor of the normal determined by `(p, z, ζ)`. -/
def backwardScale (χ : P × E × E → ℝ) (q : P × E × E) : ℝ :=
  ‖q.2.2‖ / (2 * radialRoot (backwardHeight χ q (backwardDisp χ q))
    (backwardShift χ q (backwardDisp χ q)) (direction q.2.2))

/-- The covector `(x, ξ)` transformed to `(p, z, ζ)`. -/
def backward (χ : P × E × E → ℝ) (q : P × E × E) : E × E :=
  (q.2.1 - backwardDisp χ q,
    q.2.2 + backwardScale χ q • gradBase χ (q.1, q.2.1 - backwardDisp χ q, backwardDisp χ q))

/-- The time covariable `a ∂ₚρ = -a ∂ₚχ` of the transformation at `(p, x, ξ)`. -/
def covariable (χ : P × E × E → ℝ) (q : P × E × E) : P →L[ℝ] ℝ :=
  -(forwardScale χ q • timeDeriv χ (q.1, q.2.1, forwardDisp χ q))

namespace IsSmallProfile

variable {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
include h

/-- The bounds on the data of the forward equation. -/
theorem forward_bounds (q : P × E × E) :
    (∀ w, |forwardHeight χ q w| ≤ 1 / 4) ∧ (∀ w, ‖forwardShift χ q w‖ ≤ 1 / 4) ∧
      LipschitzWith (1 / 20) (forwardHeight χ q) ∧ LipschitzWith (1 / 20) (forwardShift χ q) := by
  have hmap : LipschitzWith 1 fun w : E => (q.2.1, w) := LipschitzWith.prodMk_left q.2.1
  refine ⟨fun w => (h.abs_le _).trans (by norm_num), fun w => ?_, ?_, ?_⟩
  · rw [forwardShift, norm_smul]
    have h1 := norm_sub_le (gradFib χ (q.1, q.2.1, w)) (gradBase χ (q.1, q.2.1, w))
    have h2 := h.norm_gradFib_le (q.1, q.2.1, w)
    have h3 := h.norm_gradBase_le (q.1, q.2.1, w)
    norm_num
    linarith
  · exact ((h.lipschitz q.1).comp hmap).weaken (by rw [← NNReal.coe_le_coe]; norm_num)
  · refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    have h2 := ((h.lipschitz_gradFib q.1).comp hmap).dist_le_mul w w'
    have h3 := ((h.lipschitz_gradBase q.1).comp hmap).dist_le_mul w w'
    simp only [dist_eq_norm, Function.comp_apply, mul_one, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at h2 h3
    rw [dist_eq_norm, dist_eq_norm, forwardShift, forwardShift, ← smul_sub, sub_sub_sub_comm,
      norm_smul]
    have h4 := norm_sub_le (gradFib χ (q.1, q.2.1, w) - gradFib χ (q.1, q.2.1, w'))
      (gradBase χ (q.1, q.2.1, w) - gradBase χ (q.1, q.2.1, w'))
    norm_num at h2 h3 ⊢
    linarith [norm_nonneg (w - w')]

/-- The bounds on the data of the backward equation. -/
theorem backward_bounds (q : P × E × E) :
    (∀ w, |backwardHeight χ q w| ≤ 1 / 4) ∧ (∀ w, ‖backwardShift χ q w‖ ≤ 1 / 4) ∧
      LipschitzWith (1 / 20) (backwardHeight χ q) ∧
      LipschitzWith (1 / 20) (backwardShift χ q) := by
  have hmap : LipschitzWith 1 fun w : E => (q.2.1 - w, w) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    simp [dist_eq_norm, norm_sub_rev]
  refine ⟨fun w => (h.abs_le _).trans (by norm_num), fun w => ?_, ?_, ?_⟩
  · rw [backwardShift, norm_smul]
    have h2 := h.norm_gradFib_le (q.1, q.2.1 - w, w)
    norm_num
    linarith
  · exact ((h.lipschitz q.1).comp hmap).weaken (by rw [← NNReal.coe_le_coe]; norm_num)
  · refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    have h2 := ((h.lipschitz_gradFib q.1).comp hmap).dist_le_mul w w'
    simp only [dist_eq_norm, Function.comp_apply, mul_one, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at h2
    rw [dist_eq_norm, dist_eq_norm, backwardShift, backwardShift, ← smul_sub, norm_smul]
    norm_num at h2 ⊢
    linarith [norm_nonneg (w - w')]

/-- The forward displacement solves its equation. -/
theorem forwardDisp_spec {q : P × E × E} (hq : q.2.2 ≠ 0) :
    radialStep (forwardHeight χ q (forwardDisp χ q)) (forwardShift χ q (forwardDisp χ q))
      (direction q.2.2) = forwardDisp χ q := by
  obtain ⟨b1, b2, b3, b4⟩ := h.forward_bounds q
  exact Classical.epsilon_spec
    (existsUnique_radialStep_eq (norm_direction hq) b1 b2 b3 b4).exists

/-- The backward displacement solves its equation. -/
theorem backwardDisp_spec {q : P × E × E} (hq : q.2.2 ≠ 0) :
    radialStep (backwardHeight χ q (backwardDisp χ q)) (backwardShift χ q (backwardDisp χ q))
      (direction q.2.2) = backwardDisp χ q := by
  obtain ⟨b1, b2, b3, b4⟩ := h.backward_bounds q
  exact Classical.epsilon_spec
    (existsUnique_radialStep_eq (norm_direction hq) b1 b2 b3 b4).exists

/-- The forward factor is positive. -/
theorem forwardScale_pos {q : P × E × E} (hq : q.2.2 ≠ 0) : 0 < forwardScale χ q := by
  obtain ⟨b1, b2, -, -⟩ := h.forward_bounds q
  have := two_fifths_le_radialRoot (norm_direction hq) (b1 (forwardDisp χ q))
    (b2 (forwardDisp χ q))
  exact div_pos (norm_pos_iff.2 hq) (by linarith)

/-- The forward transform satisfies the relation. -/
theorem transforms_forward {p : P} {x ξ : E} (hξ : ξ ≠ 0) :
    Transforms χ p (x, ξ) (forward χ (p, x, ξ)) := by
  set q : P × E × E := (p, x, ξ) with hq
  obtain ⟨b1, b2, -, -⟩ := h.forward_bounds q
  set w := forwardDisp χ q with hw
  set s := radialRoot (forwardHeight χ q w) (forwardShift χ q w) (direction ξ) with hs
  have hspec := h.forwardDisp_spec (q := q) hξ
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num)
    (two_fifths_le_radialRoot (norm_direction hξ) (b1 w) (b2 w))
  have hwe : w = forwardShift χ q w + s • direction ξ := hspec.symm
  have hz : (forward χ q).1 - x = w := by simp [forward, hq, hw]
  refine ⟨forwardScale χ q, h.forwardScale_pos hξ, ?_, ?_, ?_⟩
  all_goals simp only [hz]
  · exact (congrArg (‖·‖ ^ 2) hspec).symm.trans
      (norm_radialStep_sq (norm_direction hξ) (b1 w) (b2 w))
  · have e1 : (2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w) =
        (2 * s) • direction ξ := by
      conv_lhs => arg 1; arg 1; rw [hwe]
      simp only [forwardShift, hq]
      module
    rw [e1, smul_smul, forwardScale, ← hw]
    change ξ = (‖ξ‖ / (2 * s) * (2 * s)) • direction ξ
    rw [div_mul_cancel₀ _ (by positivity), norm_smul_direction]
  · have e1 : (2 : ℝ) • w - gradFib χ (p, x, w) =
        (2 * s) • direction ξ - gradBase χ (p, x, w) := by
      conv_lhs => arg 1; rw [hwe]
      simp only [forwardShift, hq]
      module
    rw [e1, smul_sub, smul_smul, forward, forwardScale, ← hw]
    change ξ - (‖ξ‖ / (2 * s)) • gradBase χ (p, x, w) =
      (‖ξ‖ / (2 * s) * (2 * s)) • direction ξ - (‖ξ‖ / (2 * s)) • gradBase χ (p, x, w)
    rw [div_mul_cancel₀ _ (by positivity), norm_smul_direction]

/-- The backward transform satisfies the relation. -/
theorem transforms_backward {p : P} {z ζ : E} (hζ : ζ ≠ 0) :
    Transforms χ p (backward χ (p, z, ζ)) (z, ζ) := by
  set q : P × E × E := (p, z, ζ) with hq
  obtain ⟨b1, b2, -, -⟩ := h.backward_bounds q
  set w := backwardDisp χ q with hw
  set s := radialRoot (backwardHeight χ q w) (backwardShift χ q w) (direction ζ) with hs
  have hspec := h.backwardDisp_spec (q := q) hζ
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num)
    (two_fifths_le_radialRoot (norm_direction hζ) (b1 w) (b2 w))
  have hwe : w = backwardShift χ q w + s • direction ζ := hspec.symm
  have hx : (backward χ q).1 = z - w := by simp [backward, hq, hw]
  have hz : z - (z - w) = w := sub_sub_cancel z w
  have ha : backwardScale χ q = ‖ζ‖ / (2 * s) := rfl
  have e1 : (2 : ℝ) • w - gradFib χ (p, z - w, w) = (2 * s) • direction ζ := by
    conv_lhs => arg 1; rw [hwe]
    simp only [backwardShift, hq]
    module
  refine ⟨‖ζ‖ / (2 * s), div_pos (norm_pos_iff.2 hζ) (by positivity), ?_, ?_, ?_⟩
  all_goals simp only [hx, hz]
  · exact (congrArg (‖·‖ ^ 2) hspec).symm.trans
      (norm_radialStep_sq (norm_direction hζ) (b1 w) (b2 w))
  · change ζ + backwardScale χ q • gradBase χ (p, z - w, w) = _
    have e2 : (2 : ℝ) • w + gradBase χ (p, z - w, w) - gradFib χ (p, z - w, w) =
        (2 * s) • direction ζ + gradBase χ (p, z - w, w) := by rw [← e1]; abel
    rw [e2, smul_add, smul_smul, div_mul_cancel₀ _ (by positivity), norm_smul_direction, ha]
  · rw [e1, smul_smul, div_mul_cancel₀ _ (by positivity), norm_smul_direction]

/-- From a non-zero covector the relation has one value. -/
theorem transforms_iff_forward {p : P} {x ξ : E} (hξ : ξ ≠ 0) {v' : E × E} :
    Transforms χ p (x, ξ) v' ↔ v' = forward χ (p, x, ξ) := by
  refine ⟨?_, fun h1 => h1 ▸ h.transforms_forward hξ⟩
  rintro ⟨a, ha, hn, h1, h2⟩
  dsimp only at hn h1 h2
  set q : P × E × E := (p, x, ξ) with hq
  obtain ⟨b1, b2, b3, b4⟩ := h.forward_bounds q
  set w := v'.1 - x with hw
  have e1 : w = forwardShift χ q w + (‖ξ‖ / (2 * a)) • direction ξ := by
    rw [div_eq_inv_mul, ← smul_smul, norm_smul_direction, h1, smul_smul,
      show (2 * a)⁻¹ * a = 1 / 2 by field_simp]
    simp only [forwardShift, hq]
    module
  obtain ⟨hroot, hstep⟩ := eq_radialStep (norm_direction hξ) (b1 w) (b2 w)
    (div_pos (norm_pos_iff.2 hξ) (by positivity)) e1 hn
  have hwd : w = forwardDisp χ q :=
    (existsUnique_radialStep_eq (norm_direction hξ) b1 b2 b3 b4).unique hstep.symm
      (h.forwardDisp_spec (q := q) hξ)
  have hsc : forwardScale χ q = a := by
    rw [forwardScale, ← hwd]
    change ‖ξ‖ / (2 * radialRoot (forwardHeight χ q w) (forwardShift χ q w) (direction ξ)) = a
    rw [← hroot]
    have : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    field_simp
  refine Prod.ext ?_ ?_
  · change v'.1 = x + forwardDisp χ q
    rw [← hwd, hw]; abel
  · change v'.2 = ξ - forwardScale χ q • gradBase χ (p, x, forwardDisp χ q)
    rw [← hwd, hsc, h2, h1]
    module

/-- To a non-zero covector the relation has one value. -/
theorem transforms_iff_backward {p : P} {z ζ : E} (hζ : ζ ≠ 0) {v : E × E} :
    Transforms χ p v (z, ζ) ↔ v = backward χ (p, z, ζ) := by
  refine ⟨?_, fun h1 => h1 ▸ h.transforms_backward hζ⟩
  rintro ⟨a, ha, hn, h1, h2⟩
  dsimp only at hn h1 h2
  set q : P × E × E := (p, z, ζ) with hq
  obtain ⟨b1, b2, b3, b4⟩ := h.backward_bounds q
  set w := z - v.1 with hw
  have hx : v.1 = z - w := by rw [hw]; abel
  rw [hx] at hn h1 h2
  have e1 : w = backwardShift χ q w + (‖ζ‖ / (2 * a)) • direction ζ := by
    rw [div_eq_inv_mul, ← smul_smul, norm_smul_direction, h2, smul_smul,
      show (2 * a)⁻¹ * a = 1 / 2 by field_simp]
    simp only [backwardShift, hq]
    module
  obtain ⟨hroot, hstep⟩ := eq_radialStep (norm_direction hζ) (b1 w) (b2 w)
    (div_pos (norm_pos_iff.2 hζ) (by positivity)) e1 hn
  have hwd : w = backwardDisp χ q :=
    (existsUnique_radialStep_eq (norm_direction hζ) b1 b2 b3 b4).unique hstep.symm
      (h.backwardDisp_spec (q := q) hζ)
  have hsc : backwardScale χ q = a := by
    rw [backwardScale, ← hwd]
    change ‖ζ‖ / (2 * radialRoot (backwardHeight χ q w) (backwardShift χ q w) (direction ζ)) = a
    rw [← hroot]
    have : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 hζ
    field_simp
  refine Prod.ext ?_ ?_
  · change v.1 = z - backwardDisp χ q
    rw [← hwd, hx]
  · change v.2 = ζ + backwardScale χ q • gradBase χ (p, z - backwardDisp χ q, backwardDisp χ q)
    rw [← hwd, hsc, h1, h2]
    module

/-- The forward transform of a non-zero covector is non-zero. -/
theorem forward_ne_zero {q : P × E × E} (hq : q.2.2 ≠ 0) : (forward χ q).2 ≠ 0 :=
  (h.ne_zero_of_transforms (h.transforms_forward (p := q.1) (x := q.2.1) hq)).2

/-- The backward transform of a non-zero covector is non-zero. -/
theorem backward_ne_zero {q : P × E × E} (hq : q.2.2 ≠ 0) : (backward χ q).2 ≠ 0 :=
  (h.ne_zero_of_transforms (h.transforms_backward (p := q.1) (z := q.2.1) hq)).1

/-- The backward transform inverts the forward one. -/
theorem backward_forward {q : P × E × E} (hq : q.2.2 ≠ 0) :
    backward χ (q.1, forward χ q) = q.2 :=
  ((h.transforms_iff_backward (h.forward_ne_zero hq)).1
    (h.transforms_forward (p := q.1) (x := q.2.1) hq)).symm

/-- The forward transform inverts the backward one. -/
theorem forward_backward {q : P × E × E} (hq : q.2.2 ≠ 0) :
    forward χ (q.1, backward χ q) = q.2 :=
  ((h.transforms_iff_forward (h.backward_ne_zero hq)).1
    (h.transforms_backward (p := q.1) (z := q.2.1) hq)).symm

/-- The forward transform is positively homogeneous. -/
theorem forward_smul {p : P} {x ξ : E} (hξ : ξ ≠ 0) {c : ℝ} (hc : 0 < c) :
    forward χ (p, x, c • ξ) = ((forward χ (p, x, ξ)).1, c • (forward χ (p, x, ξ)).2) := by
  refine ((h.transforms_iff_forward (smul_ne_zero hc.ne' hξ)).1 ?_).symm
  obtain ⟨a, ha, hn, h1, h2⟩ := h.transforms_forward (p := p) (x := x) hξ
  refine ⟨c * a, mul_pos hc ha, hn, ?_, ?_⟩
  · rw [← smul_smul]; exact congrArg (c • ·) h1
  · rw [← smul_smul]; exact congrArg (c • ·) h2

/-- The forward displacement is smooth. -/
theorem contDiffOn_forwardDisp [CompleteSpace P] :
    ContDiffOn ℝ ∞ (forwardDisp χ) {q : P × E × E | q.2.2 ≠ 0} := by
  refine contDiffOn_of_eq_of_lipschitz (k := 1 / 2) (isOpen_ne_fun (by fun_prop) continuous_const)
    (T := fun q w => radialStep (forwardHeight χ q w) (forwardShift χ q w) (direction q.2.2))
    (by norm_num) (fun v hv => ContDiffAt.contDiffWithinAt ?_) (fun q hq => ?_)
    fun q hq => h.forwardDisp_spec hq
  · have hv' : v.1.2.2 ≠ 0 := hv.1
    obtain ⟨b1, b2, -, -⟩ := h.forward_bounds v.1
    have hm : ContDiff ℝ ∞ fun v : (P × E × E) × E => (v.1.1, v.1.2.1, v.2) := by fun_prop
    have hu : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => direction v.1.2.2) v :=
      (contDiffAt_direction hv').comp v (contDiffAt_snd.comp v (contDiffAt_snd.comp v contDiffAt_fst))
    have hH : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => forwardHeight χ v.1 v.2) v :=
      (h.smooth.comp hm).contDiffAt
    have hE : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => forwardShift χ v.1 v.2) v :=
      (((h.contDiff_gradFib.comp hm).sub (h.contDiff_gradBase.comp hm)).const_smul
        (1 / 2 : ℝ)).contDiffAt
    have hR : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => radialRadicand (forwardHeight χ v.1 v.2)
        (forwardShift χ v.1 v.2) (direction v.1.2.2)) v :=
      ((contDiffAt_const.add hH).sub (hE.norm_sq ℝ)).add ((hE.inner ℝ hu).pow 2)
    refine hE.add ((((hE.inner ℝ hu).neg).add (hR.sqrt ?_)).smul hu)
    have := one_half_le_radialRadicand (u := direction v.1.2.2) (b1 v.2) (b2 v.2)
    linarith
  · obtain ⟨b1, b2, b3, b4⟩ := h.forward_bounds q
    exact lipschitzWith_radialStep (norm_direction hq) b1 b2 b3 b4

/-- The backward displacement is smooth. -/
theorem contDiffOn_backwardDisp [CompleteSpace P] :
    ContDiffOn ℝ ∞ (backwardDisp χ) {q : P × E × E | q.2.2 ≠ 0} := by
  refine contDiffOn_of_eq_of_lipschitz (k := 1 / 2) (isOpen_ne_fun (by fun_prop) continuous_const)
    (T := fun q w => radialStep (backwardHeight χ q w) (backwardShift χ q w) (direction q.2.2))
    (by norm_num) (fun v hv => ContDiffAt.contDiffWithinAt ?_) (fun q hq => ?_)
    fun q hq => h.backwardDisp_spec hq
  · have hv' : v.1.2.2 ≠ 0 := hv.1
    obtain ⟨b1, b2, -, -⟩ := h.backward_bounds v.1
    have hm : ContDiff ℝ ∞ fun v : (P × E × E) × E => (v.1.1, v.1.2.1 - v.2, v.2) := by fun_prop
    have hu : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => direction v.1.2.2) v :=
      (contDiffAt_direction hv').comp v (contDiffAt_snd.comp v (contDiffAt_snd.comp v contDiffAt_fst))
    have hH : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => backwardHeight χ v.1 v.2) v :=
      (h.smooth.comp hm).contDiffAt
    have hE : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => backwardShift χ v.1 v.2) v :=
      ((h.contDiff_gradFib.comp hm).const_smul (1 / 2 : ℝ)).contDiffAt
    have hR : ContDiffAt ℝ ∞ (fun v : (P × E × E) × E => radialRadicand
        (backwardHeight χ v.1 v.2) (backwardShift χ v.1 v.2) (direction v.1.2.2)) v :=
      ((contDiffAt_const.add hH).sub (hE.norm_sq ℝ)).add ((hE.inner ℝ hu).pow 2)
    refine hE.add ((((hE.inner ℝ hu).neg).add (hR.sqrt ?_)).smul hu)
    have := one_half_le_radialRadicand (u := direction v.1.2.2) (b1 v.2) (b2 v.2)
    linarith
  · obtain ⟨b1, b2, b3, b4⟩ := h.backward_bounds q
    exact lipschitzWith_radialStep (norm_direction hq) b1 b2 b3 b4

/-- The forward transform is smooth. -/
theorem contDiffOn_forward [CompleteSpace P] :
    ContDiffOn ℝ ∞ (forward χ) {q : P × E × E | q.2.2 ≠ 0} := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hw : ContDiffAt ℝ ∞ (forwardDisp χ) q := h.contDiffOn_forwardDisp.contDiffAt
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hq)
  obtain ⟨b1, b2, -, -⟩ := h.forward_bounds q
  have hu : ContDiffAt ℝ ∞ (fun q : P × E × E => direction q.2.2) q :=
    (contDiffAt_direction hq).comp q (contDiffAt_snd.comp q contDiffAt_snd)
  have hm : ContDiffAt ℝ ∞ (fun q : P × E × E => (q.1, q.2.1, forwardDisp χ q)) q := by fun_prop
  have hB := h.contDiff_gradBase.contDiffAt.comp q hm
  have hH : ContDiffAt ℝ ∞ (fun q => forwardHeight χ q (forwardDisp χ q)) q :=
    h.smooth.contDiffAt.comp q hm
  have hE : ContDiffAt ℝ ∞ (fun q => forwardShift χ q (forwardDisp χ q)) q :=
    ((h.contDiff_gradFib.contDiffAt.comp q hm).sub hB).const_smul (1 / 2 : ℝ)
  have hR : ContDiffAt ℝ ∞ (fun q => radialRadicand (forwardHeight χ q (forwardDisp χ q))
      (forwardShift χ q (forwardDisp χ q)) (direction q.2.2)) q :=
    ((contDiffAt_const.add hH).sub (hE.norm_sq ℝ)).add ((hE.inner ℝ hu).pow 2)
  have hroot : ContDiffAt ℝ ∞ (fun q => radialRoot (forwardHeight χ q (forwardDisp χ q))
      (forwardShift χ q (forwardDisp χ q)) (direction q.2.2)) q := by
    refine (hE.inner ℝ hu).neg.add (hR.sqrt ?_)
    have := one_half_le_radialRadicand (u := direction q.2.2) (b1 (forwardDisp χ q))
      (b2 (forwardDisp χ q))
    linarith
  have hne : 2 * radialRoot (forwardHeight χ q (forwardDisp χ q))
      (forwardShift χ q (forwardDisp χ q)) (direction q.2.2) ≠ 0 := by
    have := two_fifths_le_radialRoot (norm_direction hq) (b1 (forwardDisp χ q))
      (b2 (forwardDisp χ q))
    linarith
  have hS : ContDiffAt ℝ ∞ (forwardScale χ) q :=
    ((contDiffAt_norm ℝ hq).comp q (contDiffAt_snd.comp q contDiffAt_snd)).div (contDiffAt_const.mul hroot) hne
  exact ((contDiffAt_fst.comp q contDiffAt_snd).add hw).prodMk
    ((contDiffAt_snd.comp q contDiffAt_snd).sub (hS.smul hB))

/-- The backward transform is smooth. -/
theorem contDiffOn_backward [CompleteSpace P] :
    ContDiffOn ℝ ∞ (backward χ) {q : P × E × E | q.2.2 ≠ 0} := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hw : ContDiffAt ℝ ∞ (backwardDisp χ) q := h.contDiffOn_backwardDisp.contDiffAt
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hq)
  obtain ⟨b1, b2, -, -⟩ := h.backward_bounds q
  have hu : ContDiffAt ℝ ∞ (fun q : P × E × E => direction q.2.2) q :=
    (contDiffAt_direction hq).comp q (contDiffAt_snd.comp q contDiffAt_snd)
  have hm : ContDiffAt ℝ ∞
      (fun q : P × E × E => (q.1, q.2.1 - backwardDisp χ q, backwardDisp χ q)) q := by fun_prop
  have hB := h.contDiff_gradBase.contDiffAt.comp q hm
  have hH : ContDiffAt ℝ ∞ (fun q => backwardHeight χ q (backwardDisp χ q)) q :=
    h.smooth.contDiffAt.comp q hm
  have hE : ContDiffAt ℝ ∞ (fun q => backwardShift χ q (backwardDisp χ q)) q :=
    (h.contDiff_gradFib.contDiffAt.comp q hm).const_smul (1 / 2 : ℝ)
  have hR : ContDiffAt ℝ ∞ (fun q => radialRadicand (backwardHeight χ q (backwardDisp χ q))
      (backwardShift χ q (backwardDisp χ q)) (direction q.2.2)) q :=
    ((contDiffAt_const.add hH).sub (hE.norm_sq ℝ)).add ((hE.inner ℝ hu).pow 2)
  have hroot : ContDiffAt ℝ ∞ (fun q => radialRoot (backwardHeight χ q (backwardDisp χ q))
      (backwardShift χ q (backwardDisp χ q)) (direction q.2.2)) q := by
    refine (hE.inner ℝ hu).neg.add (hR.sqrt ?_)
    have := one_half_le_radialRadicand (u := direction q.2.2) (b1 (backwardDisp χ q))
      (b2 (backwardDisp χ q))
    linarith
  have hne : 2 * radialRoot (backwardHeight χ q (backwardDisp χ q))
      (backwardShift χ q (backwardDisp χ q)) (direction q.2.2) ≠ 0 := by
    have := two_fifths_le_radialRoot (norm_direction hq) (b1 (backwardDisp χ q))
      (b2 (backwardDisp χ q))
    linarith
  have hS : ContDiffAt ℝ ∞ (backwardScale χ) q :=
    ((contDiffAt_norm ℝ hq).comp q (contDiffAt_snd.comp q contDiffAt_snd)).div (contDiffAt_const.mul hroot) hne
  exact ((contDiffAt_fst.comp q contDiffAt_snd).sub hw).prodMk
    ((contDiffAt_snd.comp q contDiffAt_snd).add (hS.smul hB))

/-- The transformation preserves the form `ξ dx` up to the time covariable:
`ζ · dz = ξ · dx - (a ∂ₚρ) dp`. -/
theorem inner_fderiv_forward [CompleteSpace P] {q : P × E × E} (hq : q.2.2 ≠ 0)
    (v : P × E × E) :
    ⟪(forward χ q).2, (fderiv ℝ (forward χ) q v).1⟫ = ⟪q.2.2, v.2.1⟫ - covariable χ q v.1 := by
  have hopen : {q : P × E × E | q.2.2 ≠ 0} ∈ 𝓝 q :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hq
  have hF : DifferentiableAt ℝ (forward χ) q :=
    (h.contDiffOn_forward.contDiffAt hopen).differentiableAt (by simp)
  have hm : HasFDerivAt (fun q : P × E × E => (q.1, q.2.1, (forward χ q).1))
      ((ContinuousLinearMap.fst ℝ P (E × E)).prod
        (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ P (E × E))).prod
          ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (forward χ) q)))) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
      (hasFDerivAt_fst.comp q hF.hasFDerivAt))
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_equation (q := (q.1, q.2.1, (forward χ q).1))
    (h.differentiable _)
  have hzero : (fun q : P × E × E => ‖(forward χ q).1 - q.2.1‖ ^ 2 - 1 -
      χ (q.1, q.2.1, (forward χ q).1 - q.2.1)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with r hr
    obtain ⟨a, -, hn, -, -⟩ := h.transforms_forward (p := r.1) (x := r.2.1) hr
    change ‖(forward χ r).1 - r.2.1‖ ^ 2 = 1 + χ (r.1, r.2.1, (forward χ r).1 - r.2.1) at hn
    linarith
  have hcomp := (hD.comp q hm).congr_of_eventuallyEq hzero.symm
  have h0 := congrArg (fun L : P × E × E →L[ℝ] ℝ => L v)
    (hcomp.unique (hasFDerivAt_const (0 : ℝ) q))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, hD'] at h0
  obtain ⟨a, ha, hn, h1, h2⟩ := h.transforms_forward (p := q.1) (x := q.2.1) hq
  have hw : (forward χ q).1 - q.2.1 = forwardDisp χ q := by simp [forward]
  have hsc : a = forwardScale χ q := by
    have e : (forward χ q).2 = q.2.2 - forwardScale χ q • gradBase χ (q.1, q.2.1,
        forwardDisp χ q) := rfl
    obtain ⟨b1, b2, -, -⟩ := h.forward_bounds q
    have e1 : forwardDisp χ q = forwardShift χ q (forwardDisp χ q) +
        (‖q.2.2‖ / (2 * a)) • direction q.2.2 := by
      rw [div_eq_inv_mul, ← smul_smul, norm_smul_direction]
      conv_rhs => arg 2; rw [h1, hw, smul_smul, show (2 * a)⁻¹ * a = 1 / 2 by field_simp]
      simp only [forwardShift]
      module
    obtain ⟨hroot, -⟩ := eq_radialStep (norm_direction hq) (b1 _) (b2 _)
      (div_pos (norm_pos_iff.2 hq) (by positivity)) e1 (by rw [hw] at hn; exact hn)
    rw [forwardScale, ← hroot]
    have : ‖q.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
    field_simp
  have hcov : covariable χ q v.1 =
      -(a * timeDeriv χ (q.1, q.2.1, (forward χ q).1 - q.2.1) v.1) := by
    simp [covariable, hw, hsc]
  rw [hcov, h1, h2, real_inner_smul_left, real_inner_smul_left]
  linear_combination a * h0

end IsSmallProfile

end MicrolocalSheaf
