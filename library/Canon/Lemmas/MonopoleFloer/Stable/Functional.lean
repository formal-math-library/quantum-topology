/-
The functional for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.EnergyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# The functional for changed perturbations

If the perturbation changes less and less, the differences of the perturbed Chern-Simons-Dirac
functional at pairs that converge tend to its difference at the limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_functional_change_sub_le`: the change of the
  functional.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_functional_change_sub`: **limits of the
  functional**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Gauge transformations change the functional by constants, which do not depend on the
perturbation. -/
theorem functional_perturb_gaugeField_sub
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    (D.perturb hq).functional (gaugeField D.isLocalFrameOn D.field g y) -
      (D.perturb hq).functional y =
        D.functional (gaugeField D.isLocalFrameOn D.field g x) - D.functional x := by
  have h1 (D : SliceDatum) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
      {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) := congrArg₂ (· + ·)
    (chernSimonsDirac_gaugeField D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero hg hx)
    (D.isTame.exists_gradient.choose_spec.1 g hg x hx)
  have h2 (a b c : ℝ) : a - c + b - (a + b) = -c := by ring
  exact (congrArg (· - _) (h1 (D.perturb hq) hy hg)).trans <|
    (h2 _ _ _).trans ((h2 _ _ _).symm.trans (congrArg (· - _) (h1 D hx hg)).symm)

/-- Gauge transformations keep the differences of the functional. -/
theorem functional_gaugeField_sub {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hy : IsSmoothField y) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.functional (gaugeField D.isLocalFrameOn D.field g y) -
      D.functional (gaugeField D.isLocalFrameOn D.field g x) = D.functional y - D.functional x :=
  sub_eq_sub_iff_sub_eq_sub.1 (functional_perturb_gaugeField_sub D.isTame hx hy hg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily D.isLocalFrameOn D.field E)

/-- The change of the functional is bounded by the change of the perturbation. -/
theorem exists_abs_functional_change_sub_le : ∃ C : ℝ, ∀ ε x y, IsSmoothField x →
    IsSmoothField y → |(D.change Q ε).functional y - (D.change Q ε).functional x -
      (D.functional y - D.functional x)| ≤
        C * ‖ε‖ * (fieldNorm D.frame 0 x + fieldNorm D.frame 0 y + 1) ^ 2 := by
  have he := D.isLocalFrameOn
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  refine ⟨2 * |C|, fun ε x y hx hy => ?_⟩
  have hN (z) : 0 ≤ fieldNorm D.frame 0 z := Real.sqrt_nonneg _
  have hh : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
  set A := fieldNorm D.frame 0 x + fieldNorm D.frame 0 y
  have hA : 0 ≤ A := add_nonneg (hN x) (hN y)
  have hyx : fieldNorm D.frame 0 (y - x) ≤ A := by
    have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
    have h1 := fieldNorm_sub_le he hy h0 hx 0
    rwa [fieldNorm_sub_comm he h0 hx, sub_zero, sub_zero, add_comm] at h1
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fieldInner D.frame (Q.map ε (x + s • (y - x))) (y - x)‖ ≤
        2 * |C| * ‖ε‖ * (A + 1) ^ 2 := by
    have hs' := isSmoothField_add_smul hx hh s
    have h2 : fieldNorm D.frame 0 (x + s • (y - x)) ≤ 2 * A := by
      refine (fieldNorm_add_le he 0 hx (isSmoothField_smul hh s)).trans ?_
      rw [fieldNorm_smul he 0 hh, abs_of_nonneg hs.1]
      linarith [mul_le_of_le_one_left (hN (y - x)) hs.2, hN y]
    have h3 : fieldNorm D.frame 0 (Q.map ε (x + s • (y - x))) ≤ |C| * ‖ε‖ * (2 * A + 1) :=
      (hC ε _ hs').trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg ε))
        (by linarith [sqrt_integral_spinor_le he hs']) (by positivity) (by positivity))
    refine (abs_fieldInner_le he (Q.isSmoothField ε hs') hh).trans
      ((mul_le_mul h3 hyx (hN _) (by positivity)).trans ?_)
    have h4 : (2 * A + 1) * A ≤ 2 * (A + 1) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ |C| * ‖ε‖)]
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ =>
      (D.change Q ε).functional (x + s • (y - x)) - D.functional (x + s • (y - x)))
      (fieldInner D.frame (Q.map ε (x + s • (y - x))) (y - x)) s := by
    refine (((D.change Q ε).isGradientOf_functional.hasDerivAt_line hx hh s).sub
      (D.isGradientOf_functional.hasDerivAt_line hx hh s)).congr_deriv ?_
    have hs' := isSmoothField_add_smul hx hh s
    have h3 : gradient (D.change Q ε).isLocalFrameOn (D.change Q ε).field
        (D.change Q ε).perturbation (x + s • (y - x)) =
        gradient D.isLocalFrameOn D.field D.perturbation (x + s • (y - x)) +
          Q.map ε (x + s • (y - x)) := by
      rw [gradient_eq_add he D.field D.perturbation, add_assoc]
      exact gradient_eq_add he D.field _ _
    rw [h3, fieldInner_add_left he (isSmoothField_apply (isSmoothMap_gradient
      (SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero)
        D.isTame.smooth) hs') (Q.isSmoothField ε hs') hh]
    exact add_sub_cancel_left _ _
  have h3 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h2 s).hasDerivWithinAt) h1 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, norm_one, mul_one,
    Real.norm_eq_abs] at h3
  refine (congrArg abs ?_).trans_le h3
  ring

variable {Q} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
include hε

/-- **Limits of the functional**, up to constants, if the perturbation changes less and less. -/
theorem tendsto_functional_change_sub {x y : ℕ → MonopoleFloer.Field D.Slice}
    {x₀ y₀ : MonopoleFloer.Field D.Slice} (hx : ∀ n, IsSmoothField (x n))
    (hy : ∀ n, IsSmoothField (y n)) (hx₀ : IsSmoothField x₀) (hy₀ : IsSmoothField y₀)
    (h : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x n - x₀)) atTop (𝓝 0))
    (h' : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - y₀)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.change Q (ε n)).functional (y n) - (D.change Q (ε n)).functional (x n))
      atTop (𝓝 (D.functional y₀ - D.functional x₀)) := by
  have he := D.isLocalFrameOn
  obtain ⟨C, hC⟩ := exists_abs_functional_change_sub_le Q
  refine (tendsto_iff_of_dist ?_).2 ((D.tendsto_functional hy hy₀ h').sub
    (D.tendsto_functional hx hx₀ h))
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := ((((h 0).add_const (fieldNorm D.frame 0 x₀)).add
    ((h' 0).add_const (fieldNorm D.frame 0 y₀))).add_const 1).pow 2
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hC (ε n) (x n) (y n) (hx n) (hy n)).trans ?_)
    (by simpa using (hε.norm.const_mul |C|).mul h1)
  have h2 {x x₀ : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hx₀ : IsSmoothField x₀) :
      fieldNorm D.frame 0 x ≤ fieldNorm D.frame 0 (x - x₀) + fieldNorm D.frame 0 x₀ := by
    simpa using fieldNorm_sub_le he hx hx₀ h0 0
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    (pow_le_pow_left₀ ?_ ?_ 2) (sq_nonneg _) (by positivity)
  · exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one
  · linarith [h2 (hx n) hx₀, h2 (hy n) hy₀]

/-- **The functional along limits** of paths falls by at most as much as along the paths. -/
theorem functional_sub_le_of_tendsToPath {y : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hy : ∀ n, IsSmoothFamily (y n)) {σ : ℕ → ℝ} {g : ℕ → D.Slice → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup D.Slice) {w : ℝ → MonopoleFloer.Field D.Slice}
    (hw : IsSmoothFamily w) (h : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (y n (σ n + t))) w) {A : ℝ}
    (hA : ∀ n s t, s ≤ t → (D.change Q (ε n)).functional (y n s) -
      (D.change Q (ε n)).functional (y n t) ≤ A) {s t : ℝ} (hst : s ≤ t) :
    D.functional (w s) - D.functional (w t) ≤ A := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hys (n : ℕ) (t : ℝ) := isSmoothField_slice (hy n) (σ n + t)
  have hgy (n : ℕ) (t : ℝ) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hg n) (hys n t)
  have h1 (t : ℝ) (k : ℕ) : Tendsto (fun n => fieldNorm D.frame k
      (gaugeField D.isLocalFrameOn D.field (g n) (y n (σ n + t)) - w t)) atTop (𝓝 0) :=
    h.tendsto_fieldNorm_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hg hy hw
      (mem_univ t) (mem_univ (t + 1)) le_rfl ⟨le_rfl, by linarith⟩ k
  refine le_of_tendsto' (tendsto_functional_change_sub (Q := Q) hε (fun n => hgy n t)
    (fun n => hgy n s) (isSmoothField_slice hw t) (isSmoothField_slice hw s) (h1 t) (h1 s))
      fun n => ?_
  exact ((D.change Q (ε n)).functional_gaugeField_sub (hys n t) (hys n s) (hg n)).trans_le
    (hA n _ _ (by linarith))

end FurtherProofs.MonopoleKnot.SliceDatum
