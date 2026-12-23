/-
The norms of pairs at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Norms at near times

The square mean of a pair of a one-form and a spinor depends on the frame.  For near times of a path
of data it is comparable.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_fieldNorm_transfer_le`
-/

open scoped ContDiff Manifold Matrix Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

/-- A matrix near the identity nearly keeps the length of vectors. -/
private theorem sum_sq_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, |A i j - if i = j then 1 else 0| ≤ 1 / 11) (w : Fin 3 → ℝ) :
    1 / 2 * ∑ i, w i ^ 2 ≤ ∑ i, (A *ᵥ w) i ^ 2 ∧ ∑ i, (A *ᵥ w) i ^ 2 ≤ 2 * ∑ i, w i ^ 2 := by
  have h1 (i : Fin 3) : ((A *ᵥ w) i - w i) ^ 2 ≤ 3 / 121 * ∑ i, w i ^ 2 := by
    have h2 : (A *ᵥ w) i - w i = ∑ j, (A i j - if i = j then 1 else 0) * w j := by
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [h2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ (1 / 121) fun j _ => ?_).trans_eq (by norm_num)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2).trans_eq (by norm_num)
  have h3 (i : Fin 3) : 3 / 4 * w i ^ 2 - 3 * ((A *ᵥ w) i - w i) ^ 2 ≤ (A *ᵥ w) i ^ 2 ∧
      (A *ᵥ w) i ^ 2 ≤ 5 / 4 * w i ^ 2 + 5 * ((A *ᵥ w) i - w i) ^ 2 := by
    constructor <;> nlinarith [sq_nonneg (1 / 2 * w i + 2 * ((A *ᵥ w) i - w i)),
      sq_nonneg (1 / 2 * w i - 2 * ((A *ᵥ w) i - w i))]
  have h4 : 0 ≤ ∑ i, w i ^ 2 := by positivity
  simp only [Fin.sum_univ_three] at h1 h4 ⊢
  constructor <;> linarith [h1 0, h1 1, h1 2, h3 0, h3 1, h3 2]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The norms at near times** are comparable. -/
theorem exists_fieldNorm_transfer_le (P : DataPath Y V) (t : V) : ∃ ρ > 0, ∀ s, ‖s - t‖ ≤ ρ →
    ∀ x, IsSmoothField x →
      fieldNorm (P.frame t) 0 (P.transfer s t x) ≤ 2 * fieldNorm (P.frame s) 0 x ∧
        fieldNorm (P.frame s) 0 x ≤ 2 * fieldNorm (P.frame t) 0 (P.transfer s t x) := by
  have he := P.isLocalFrameOn t
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y i j =>
    frameMatrix he (P.frame s) y i j)
      (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (P.contMDiff_frameMatrix t i)) t
  obtain ⟨C', hC0', hC'⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y =>
    frameRatio he (P.frame s) y) (contMDiff_frameRatio_family he (P.det_frameMatrix_pos · t)
      (P.contMDiff_frameMatrix t)) t
  have h1 (K : ℝ) : ∀ᶠ s in 𝓝 t, K * ‖s - t‖ ≤ 1 / 11 :=
    ((by fun_prop : Continuous fun s => K * ‖s - t‖).tendsto' t 0 (by simp)).eventually_le_const
      (by norm_num)
  obtain ⟨ρ, hρ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hC.and (hC'.and ((h1 C).and (h1 C'))))
  refine ⟨ρ, hρ, fun s hs x hx => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h2 (mem_closedBall_iff_norm.2 hs)
  set w := P.transfer s t x
  have hw : IsSmoothField w := isSmoothField_transfer hx
  have hxw : x = P.transfer t s w := by rw [transfer_transfer, transfer_self]
  have h7 (y : Y) : 1 / 4 * (‖w.2 y‖ ^ 2 + ∑ i, w.1 y i ^ 2) ≤
      frameRatio he (P.frame s) y • (‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) ∧
        frameRatio he (P.frame s) y • (‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) ≤
          4 * (‖w.2 y‖ ^ 2 + ∑ i, w.1 y i ^ 2) := by
    have h8 (i j : Fin 3) :
        |frameMatrix he (P.frame s) y i j - if i = j then 1 else 0| ≤ 1 / 11 := by
      have h9 := ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (h3 y))).trans h5
      simpa only [Pi.sub_apply, frameMatrix_self, Matrix.one_apply, Real.norm_eq_abs] using h9
    have h9 := abs_le.1 ((h4 y).trans h6)
    have h10 : frameRatio he (P.frame t) y = 1 := by simp [frameRatio, frameMatrix_self]
    rw [h10] at h9
    obtain ⟨h11, h12⟩ := sum_sq_mulVec h8 (w.1 y)
    have h13 : x.1 y = frameMatrix he (P.frame s) y *ᵥ w.1 y := congrArg (fun x => x.1 y) hxw
    rw [h13, smul_eq_mul, show x.2 y = w.2 y from rfl]
    have h14 : 0 ≤ ∑ i, w.1 y i ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg ‖w.2 y‖]
  have hi {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) (r : V) :
      Integrable (fun y => ‖v.2 y‖ ^ 2 + ∑ i, v.1 y i ^ 2) (frameVolume (P.frame r)) :=
    integrable_frameVolume (P.isLocalFrameOn r) ((hv.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv.1.continuous).pow 2))
  have i1 := hi hw t
  have i2 := (integrable_frameVolume_iff_frameRatio_smul he (P.isLocalFrameOn s)).1 (hi hx s)
  have h8 := integral_mono (i1.const_mul (1 / 4)) i2 fun y => (h7 y).1
  have h9 := integral_mono i2 (i1.const_mul 4) fun y => (h7 y).2
  rw [integral_const_mul, ← fieldNorm_zero_sq,
    ← integral_frameVolume_eq_integral_frameRatio_smul he (P.isLocalFrameOn s),
    ← fieldNorm_zero_sq] at h8 h9
  constructor <;>
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ?_ <;>
    rw [mul_pow] <;> linarith

end FurtherProofs.MonopoleKnot.DataPath
