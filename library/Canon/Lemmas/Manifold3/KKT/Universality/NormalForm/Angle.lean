/-
Angles around vertical lines in three-space.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.PrimitiveOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Angles around vertical lines

In `ℝ × ℂ` the angle around the vertical line over `c`, as a fraction of a turn, has near every
point off the line a smooth branch; the differential of all branches is the winding form.  On
the circle of radius one around the line it is the parameter.

## Main definitions and results

* `Manifold3.KKT.NormalForm.loop c w u`: the circle, from `c + w` on.
* `Manifold3.KKT.NormalForm.winding c p`: the winding form.
* `Manifold3.KKT.NormalForm.hasFDerivAt_branch`, `Manifold3.KKT.NormalForm.loop_branch`: the
  branches.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Real Topology ContDiff

noncomputable section

namespace Manifold3.KKT.NormalForm

variable {c w : ℂ}

/-- The circle of radius one about the vertical line over `c`, with parameter in turns. -/
def loop (c w : ℂ) (u : ℝ) : (ℝ × ℂ) := (0, c + w * Complex.exp ((2 * π * u : ℝ) * Complex.I))

/-- The projection to the circle of radius one about the vertical line over `c`. -/
def retract (c : ℂ) (p : (ℝ × ℂ)) : (ℝ × ℂ) := (0, c + (‖p.2 - c‖⁻¹ : ℝ) * (p.2 - c))

/-- The winding form about the vertical line over `c`: the differential of the angle in turns. -/
def winding (c : ℂ) (p : (ℝ × ℂ)) : (ℝ × ℂ) →L[ℝ] ℝ :=
  (2 * π)⁻¹ • Complex.imCLM.comp ((p.2 - c)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ)

theorem winding_apply (c : ℂ) (p v : (ℝ × ℂ)) :
    winding c p v = (2 * π)⁻¹ * (v.2 / (p.2 - c)).im := by
  rw [div_eq_inv_mul v.2]
  rfl

/-- The branch near `q` of the angle in turns about the line over `c`, measured from `w`. -/
def branch (c w : ℂ) (q p : (ℝ × ℂ)) : ℝ :=
  (2 * π)⁻¹ * ((((q.2 - c) / w).arg : ℝ) + (Complex.log ((p.2 - c) / (q.2 - c))).im)

/-- The points where the branch near `q` is smooth. -/
def branchDomain (c : ℂ) (q : (ℝ × ℂ)) : Set (ℝ × ℂ) :=
  {p | (p.2 - c) / (q.2 - c) ∈ Complex.slitPlane}

theorem contDiff_loop (c w : ℂ) : ContDiff ℝ ∞ (loop c w) :=
  contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp))

theorem loop_add_int (c w : ℂ) (u : ℝ) (k : ℤ) : loop c w (u + k) = loop c w u := by
  refine Prod.ext rfl ?_
  show c + w * _ = c + w * _
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

theorem loop_add_one (c w : ℂ) (u : ℝ) : loop c w (u + 1) = loop c w u := by
  simpa using loop_add_int c w u 1

/-- The circle is injective up to whole turns. -/
theorem exists_int_of_loop_eq (hw : w ≠ 0) {u u' : ℝ} (h : loop c w u = loop c w u') :
    ∃ k : ℤ, u = u' + k := by
  have h' := mul_left_cancel₀ hw (add_left_cancel (congrArg Prod.snd h))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  refine ⟨k, ?_⟩
  have h2 : ((2 * π * u : ℝ) : ℂ) = ((2 * π * (u' + k) : ℝ) : ℂ) :=
    mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring)
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (Complex.ofReal_injective h2)

theorem norm_loop_sub (hw : ‖w‖ = 1) (u : ℝ) : ‖(loop c w u).2 - c‖ = 1 := by
  show ‖c + w * _ - c‖ = 1
  rw [add_sub_cancel_left, norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem isOpen_branchDomain (c : ℂ) (q : (ℝ × ℂ)) : IsOpen (branchDomain c q) :=
  Complex.isOpen_slitPlane.preimage
    ((continuous_snd.sub continuous_const).div_const _)

theorem mem_branchDomain_self {q : (ℝ × ℂ)} (hq : q.2 ≠ c) : q ∈ branchDomain c q := by
  show _ ∈ Complex.slitPlane
  rw [div_self (sub_ne_zero.2 hq)]
  exact Complex.one_mem_slitPlane

theorem ne_of_mem_branchDomain {q p : (ℝ × ℂ)} (hp : p ∈ branchDomain c q) : p.2 ≠ c ∧ q.2 ≠ c := by
  have h : (p.2 - c) / (q.2 - c) ≠ 0 := Complex.slitPlane_ne_zero hp
  exact ⟨fun he => h (by simp [he]), fun he => h (by simp [he])⟩

/-- The derivative of a branch is the winding form. -/
theorem hasFDerivAt_branch (w : ℂ) {q p : (ℝ × ℂ)} (hp : p ∈ branchDomain c q) :
    HasFDerivAt (branch c w q) (winding c p) p := by
  have h1 : HasFDerivAt (fun x : (ℝ × ℂ) => (x.2 - c) / (q.2 - c))
      ((q.2 - c)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ) p := by
    refine ((hasFDerivAt_snd.sub_const c).const_smul ((q.2 - c)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp [div_eq_inv_mul]
  have h2 := Complex.imCLM.hasFDerivAt.comp p
    ((Complex.hasStrictFDerivAt_log_real hp).hasFDerivAt.comp p h1)
  refine ((h2.const_add (((q.2 - c) / w).arg)).const_smul ((2 * π)⁻¹)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨hp', hq'⟩ := ne_of_mem_branchDomain hp
  rw [winding_apply]
  show (2 * π)⁻¹ * (((p.2 - c) / (q.2 - c))⁻¹ * ((q.2 - c)⁻¹ * v.2)).im = _
  congr 2
  field_simp [sub_ne_zero.2 hp', sub_ne_zero.2 hq']

/-- A branch is smooth. -/
theorem contDiffAt_branch (w : ℂ) {q p : (ℝ × ℂ)} (hp : p ∈ branchDomain c q) :
    ContDiffAt ℝ ∞ (branch c w q) p := by
  have h1 : ContDiffAt ℝ ∞ (fun x : (ℝ × ℂ) => (x.2 - c) / (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).mul (contDiff_const (c := (q.2 - c)⁻¹))).contDiffAt
  have hl : ContDiffAt ℝ ∞ Complex.log ((p.2 - c) / (q.2 - c)) :=
    (Complex.contDiffAt_log hp).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ (fun x : (ℝ × ℂ) => Complex.log ((x.2 - c) / (q.2 - c))) p :=
    hl.comp (f := fun x : (ℝ × ℂ) => (x.2 - c) / (q.2 - c)) p h1
  have h4 : ContDiffAt ℝ ∞ (fun x : (ℝ × ℂ) => (Complex.log ((x.2 - c) / (q.2 - c))).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp (f := fun x : (ℝ × ℂ) => Complex.log ((x.2 - c) /
      (q.2 - c))) p h3
  exact contDiffAt_const.mul (contDiffAt_const.add h4)

/-- Taken around the circle, a branch is the projection to it. -/
theorem loop_branch (hw : ‖w‖ = 1) {q p : (ℝ × ℂ)} (hp : p ∈ branchDomain c q) :
    loop c w (branch c w q p) = retract c p := by
  obtain ⟨hp', hq'⟩ := ne_of_mem_branchDomain hp
  set a := (q.2 - c) / w with ha
  set b := (p.2 - c) / (q.2 - c) with hb
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hna : (‖a‖ : ℂ) ≠ 0 := by
    simp [ha, sub_ne_zero.2 hq', hw0]
  have hnb : (‖b‖ : ℂ) ≠ 0 := by
    simp [hb, sub_ne_zero.2 hp', sub_ne_zero.2 hq']
  refine Prod.ext rfl ?_
  show c + w * Complex.exp (((2 * π * branch c w q p : ℝ) : ℂ) * Complex.I) = c + _
  have h2 : 2 * π * branch c w q p = a.arg + b.arg := by
    rw [branch, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0), one_mul,
      Complex.log_im]
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  have ea := eq_div_of_mul_eq hna (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I a :
    Complex.exp ((a.arg : ℂ) * Complex.I) * ‖a‖ = a)
  have eb := eq_div_of_mul_eq hnb (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I b :
    Complex.exp ((b.arg : ℂ) * Complex.I) * ‖b‖ = b)
  rw [ea, eb, ha, hb, norm_div, norm_div, hw, div_one]
  have h3 : (‖q.2 - c‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.2 hq']
  have h4 : (‖p.2 - c‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.2 hp']
  push_cast
  field_simp [sub_ne_zero.2 hq']

/-- Branches differ by whole turns. -/
theorem exists_int_branch (hw : ‖w‖ = 1) {q q' p : (ℝ × ℂ)} (hp : p ∈ branchDomain c q)
    (hp' : p ∈ branchDomain c q') : ∃ k : ℤ, branch c w q p = branch c w q' p + k :=
  exists_int_of_loop_eq (fun h => by simp [h] at hw)
    ((loop_branch hw hp).trans (loop_branch hw hp').symm)

end Manifold3.KKT.NormalForm

end
