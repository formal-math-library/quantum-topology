/-
Scalar products of spinors and multiples of pairs are continuous for the norms of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearReducible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms

/-!
# Limits of pairs

The scalar products and the norms of the spinors of pairs converge if the pairs do, and so do the
multiples of the pairs.

## Main results

* `MonopoleFloer.tendsto_fieldNorm_smul`: the multiples.
* `MonopoleFloer.tendsto_integral_inner`: the products.
* `MonopoleFloer.tendsto_integral_norm_sq`: the norms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {α : Type*} {l : Filter α}
  {y : α → Field Y} {x : Field Y} (hy : ∀ n, IsSmoothField (y n)) (hx : IsSmoothField x)

include he hx

/-- The norm of the connection is at most that of the pair. -/
theorem fieldNorm_fst_le {k : ℕ} : fieldNorm e k (x.1, 0) ≤ fieldNorm e k x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => integral_mono_of_nonneg
    (ae_of_all _ fun _ => add_nonneg (derivNormSq_nonneg _ _ _)
      (Finset.sum_nonneg fun _ _ => derivNormSq_nonneg _ _ _))
    ((integrable_derivNormSq he hx.2 l).add (integrable_finsetSum _ fun i _ =>
      integrable_derivNormSq he (contMDiff_pi_space.1 hx.1 i) l))
    (ae_of_all _ fun y => add_le_add_left ((derivNormSq_const_zero l y).trans_le
      (derivNormSq_nonneg _ _ _)) _))

/-- The norm of a pair made from two pairs. -/
theorem fieldNorm_mk_le {k : ℕ} {z : Field Y} (hz : IsSmoothField z) :
    fieldNorm e k (x.1, z.2) ≤ fieldNorm e k x + fieldNorm e k z := by
  have h1 := fieldNorm_add_le he k (x := (x.1, 0)) (y := (0, z.2)) ⟨hx.1, contMDiff_const⟩
    ⟨contMDiff_const, hz.2⟩
  rw [Prod.mk_add_mk, add_zero, zero_add] at h1
  exact h1.trans (add_le_add (fieldNorm_fst_le he hx) (fieldNorm_snd_le he hz))

include hy

/-- Multiples of pairs converge if the pairs and the numbers do. -/
theorem tendsto_fieldNorm_smul {m : ℕ} (h : Tendsto (fun n => fieldNorm e m (y n - x)) l (𝓝 0))
    {r : α → ℝ} {s : ℝ} (hr : Tendsto r l (𝓝 s)) :
    Tendsto (fun n => fieldNorm e m (r n • y n - s • x)) l (𝓝 0) := by
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) (by
    simpa using (hr.abs.mul h).add ((hr.sub_const s).abs.mul_const (fieldNorm e m x)))
  have h1 := isSmoothField_sub (hy n) hx
  have h2 : r n • y n - s • x = r n • (y n - x) + (r n - s) • x := by module
  rw [h2]
  exact (fieldNorm_add_le he m (isSmoothField_smul h1 _) (isSmoothField_smul hx _)).trans_eq
    (by rw [fieldNorm_smul he m h1, fieldNorm_smul he m hx])

variable (h : Tendsto (fun n => fieldNorm e 0 (y n - x)) l (𝓝 0))

include h

/-- The scalar products with a spinor converge. -/
theorem tendsto_integral_inner {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) :
    Tendsto (fun n => ∫ z, ⟪χ z, (y n).2 z⟫ ∂frameVolume e) l
      (𝓝 (∫ z, ⟪χ z, x.2 z⟫ ∂frameVolume e)) := by
  have hχ' : IsSmoothField ((0, χ) : Field Y) := ⟨contMDiff_const, hχ⟩
  have hi {w : Field Y} (hw : IsSmoothField w) :
      Integrable (fun z => ⟪χ z, w.2 z⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hw.2.continuous)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using h.const_mul (fieldNorm e 0 ((0, χ) : Field Y)))
  refine Eq.trans_le ?_ (abs_fieldInner_le he hχ' (isSmoothField_sub (hy n) hx))
  rw [← integral_sub (hi (hy n)) (hi hx), Real.norm_eq_abs]
  simp [fieldInner, inner_sub_right]

/-- The norms converge. -/
theorem tendsto_integral_norm_sq : Tendsto (fun n => ∫ z, ‖(y n).2 z‖ ^ 2 ∂frameVolume e) l
    (𝓝 (∫ z, ‖x.2 z‖ ^ 2 ∂frameVolume e)) := by
  have hi {w : Field Y} (hw : IsSmoothField w) :
      Integrable (fun z => ‖w.2 z‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hw.2.continuous.norm.pow 2)
  have h1 : Tendsto (fun n => ∫ z, ‖(y n - x).2 z‖ ^ 2 ∂frameVolume e) l (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_)
      (by simpa using h.pow 2)
    have hs := isSmoothField_sub (hy n) hx
    rw [fieldNorm_zero_sq]
    refine integral_mono (hi hs) (integrable_frameVolume he ((hs.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hs.1.continuous).pow 2)))
        fun z => ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2 := (((tendsto_integral_inner he hy hx h hx.2).const_mul 2).sub_const
    (∫ z, ‖x.2 z‖ ^ 2 ∂frameVolume e)).add h1
  simp only [real_inner_self_eq_norm_sq] at h2
  refine (h2.congr fun n => ?_).trans_eq (by ring_nf)
  have i1 : Integrable (fun z => 2 * ⟪x.2 z, (y n).2 z⟫) (frameVolume e) :=
    (integrable_frameVolume he (hx.2.continuous.inner (hy n).2.continuous)).const_mul 2
  have i2 : Integrable (fun z => 2 * ⟪x.2 z, (y n).2 z⟫ - ‖x.2 z‖ ^ 2) (frameVolume e) :=
    i1.sub (hi hx)
  rw [← integral_const_mul, ← integral_sub i1 (hi hx),
    ← integral_add i2 (hi (isSmoothField_sub (hy n) hx))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.snd_sub, Pi.sub_apply, norm_sub_sq_real, real_inner_comm (x.2 z)]
  ring

end MonopoleFloer
